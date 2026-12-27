//! The machine of wrapper/big-step/vm.py: its run is the big step's transcript.
use crate::field::*;
use crate::hash::Perm;
use std::collections::VecDeque;
use std::sync::Arc;

/// feed, of an INPUT: (0, _) the proof's next element, (1, i) a public value, (2, i) a value given from outside.
pub struct Row { pub op: u8, pub src: usize, pub setb: bool, pub word: u64, pub feed: (u8, usize) }

pub struct Machine {
    pub rows: Vec<Row>, perm: Arc<Perm>, pub pc: usize, acc: E, b: E, s: [u64; 8], pub val: Vec<E>,
    pub queue: VecDeque<E>, pub given: Vec<Option<E>>, pub publics: Vec<u64>,
}

pub const IMM: u8 = 3;

impl Machine {
    pub fn new(rows: Vec<Row>, perm: Arc<Perm>, publics: Vec<u64>, given: usize) -> Self {
        Machine { rows, perm, pc: 0, acc: ZERO, b: ZERO, s: [0; 8], val: vec![], queue: VecDeque::new(),
                  given: vec![None; given], publics }
    }
    pub fn put(&mut self, v: E) { self.queue.push_back(v); }
    /// False if the row waits for data.
    fn step(&mut self) -> bool {
        let r = &self.rows[self.pc];
        let m = match r.op {
            1 => match r.feed.0 {
                1 => lift(self.publics[r.feed.1]),
                2 => match self.given[r.feed.1] { Some(v) => v, None => return false },
                _ => match self.queue.pop_front() { Some(v) => v, None => return false },
            },
            8..=13 => self.val[r.src],
            _ => ZERO,
        };
        let mut s = self.s;
        s[..3].copy_from_slice(&m);
        s[3] = r.word;
        self.s = self.perm.perm(s);
        let acc = self.acc;
        let v = match r.op {
            IMM => lift(r.word), 0 => acc, 1 | 8 => m, 2 => [self.s[0], self.s[1], self.s[2]], 9 => e_add(acc, m),
            10 => e_sub(acc, m), 11 => e_sub(m, acc), 12 => e_mul(acc, m), 13 => e_add(e_mul(acc, self.b), m),
            _ => panic!("op"),
        };
        self.acc = v;
        if r.setb { self.b = v; }
        self.val.push(v);
        self.pc += 1;
        true
    }
    pub fn run_to(&mut self, row: usize) {
        while self.pc <= row { assert!(self.step(), "the machine waits for data at row {}", self.pc); }
    }
    /// The next challenge: runs up to the next row that squeezes.
    pub fn challenge(&mut self) -> E {
        let row = (self.pc..self.rows.len()).find(|i| self.rows[*i].op == 2).expect("no challenge left");
        self.run_to(row);
        self.val[row]
    }
    /// Query q's index from the challenge of a row.
    pub fn index(&mut self, row: usize, q: u32, bits: u32) -> usize {
        self.run_to(row);
        let v = self.val[row];
        (self.perm.perm([v[0], v[1], v[2], q as u64 + 1, 0, 0, 0, 0])[0] & ((1u64 << bits) - 1)) as usize
    }
    pub fn finish(&mut self) {
        self.run_to(self.rows.len() - 1);
        assert!(self.queue.is_empty());
    }
}
