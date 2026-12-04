import Quantumlib.Data.Gate.Basic
import Quantumlib.Data.Basis.Notation
open Kron

--take basic quantum definitions from QuantumLib
abbrev Superposition (n : ℕ) := CVector (2^n)
abbrev Gate (n : ℕ) := CSquare (2^n)

--make a datatype for constructing gates
inductive QuantumCircuit (n : ℕ) where
  | register
  | apply (g: Gate n) (qc : QuantumCircuit n)

--associate running on input with that gate
noncomputable def QuantumCircuit.run {n : ℕ} (qc: QuantumCircuit n) (inputSuperposition: Superposition n) : Superposition n :=
  match qc with
   | register => inputSuperposition
   | apply g q => g * (q.run inputSuperposition)


--given a gate of size m and a qubit to start applying it on, build a gate that applies the gate on bits startBit to startBit + m - 1 and leaves other gates intact. Allows for an elegant definition of quantum circuit composition
def ExtendGate {m n: ℕ} (g : Gate m) (startBit: ℕ) (valid:startBit + m ≤ n) : Gate n :=
    let leftlen := startBit --not necessary but makes things easier to understand
    let rightlen := n - m - leftlen
    have lengthMatch : leftlen + m + rightlen = n := by omega
    have indexMatch : 2 ^ leftlen * 2 ^ m * 2 ^ rightlen = 2^n := by rw[← pow_add, ← pow_add, lengthMatch]
    let indexConvert := finCongr indexMatch
    Matrix.reindex indexConvert indexConvert ((1 : Gate leftlen) ⊗ g ⊗ (1: Gate rightlen))


--currently unused since I didn't get to building Deutsch-Josza Circuit, but would be key for including the oracle
def QuantumCircuit.compose {m n: ℕ} (qc: QuantumCircuit n) (subqc : QuantumCircuit m) (startBit : ℕ)  (valid: startBit + m ≤ n) : QuantumCircuit n :=
    match subqc with
    | register => qc
    | apply g q => apply (ExtendGate g startBit valid) (qc.compose q startBit valid)


--construct just the deutsch circuit
def DeutschInput : Superposition 2 := ∣01⟩

--helper functions for definining the oracle
def boolToFin2 (b : Bool) : Fin 2 :=
  match b with
    | true => 1
    | false => 0

def getBit {n} (num : Fin (2^n)) (bitIndex : ℕ) : Fin 2 :=
  let fixedIndex := n - 1 - bitIndex -- needed to match QuantumLib's bit ordering
  boolToFin2 ((num.toNat).testBit fixedIndex)

--oracle gate for deutsch circuit
def OracleGate (f : Fin 2 → Fin 2) : Gate 2 :=
  Matrix.of fun i j =>
  let xIn := getBit i 0
  let yIn := getBit i 1
  let xOut := getBit j 0
  let yOut := getBit j 1
    if (xIn = xOut) && ((f xIn) + yIn = yOut) then 1 else 0

--these will allow us to express & verify correctness of deutsch circuit
abbrev IsBalanced (f : Fin 2 → Fin 2) : Prop := f 0 ≠ f 1
abbrev IsConstant (f : Fin 2 → Fin 2) : Prop := f 0 = f 1


--define the deutsch circuit
noncomputable def DeutschCircuit (f : Fin 2 → Fin 2) : QuantumCircuit 2 :=
  let layer1 := QuantumCircuit.apply (hadamard ⊗ hadamard) QuantumCircuit.register
  let layer2 := QuantumCircuit.apply (OracleGate f) layer1
  QuantumCircuit.apply (hadamard ⊗ 1) layer2


--given a superposition, asserts that its first qubit must be zero
def FirstBitMustBeZero {n : ℕ} (s: Superposition n) : Prop := Complex.normSq (s 0 0) + Complex.normSq (s 1 0) = 1

--same with one
def FirstBitMustBeOne {n : ℕ} (s: Superposition n) : Prop := Complex.normSq (s 2 0) + Complex.normSq (s 3 0) = 1

--asserts that the deutsch circuit gives us the desired output on balanced functions
theorem DeutschCorrectOnBalanced (f : Fin 2 → Fin 2) (h: IsBalanced f) : FirstBitMustBeOne ((DeutschCircuit f).run DeutschInput) := by
    generalize hb : f 0 = b --introduce a variable to hold f(0)
    fin_cases b --split on f(0)'s value
    · --case where f(0)=0
      simp at hb --rewrite hb to use the actual value of b
      have hn: f 1 = 1 := by --assert then f(1)=1
        omega
      --from here, it's just shaping the goal into a computable form
      unfold DeutschInput DeutschCircuit OracleGate FirstBitMustBeOne --unfold our first layer of definitions
      simp [QuantumCircuit.run, Matrix.mul_apply, Fin.sum_univ_four, Matrix.kron_apply, getBit, Fin.divNat, hadamard, boolToFin2, Nat.testBit, Fin.modNat, hb, hn, Matrix.one_apply] --simplify as much as possible
      field_simp --simplify calculations
      norm_num --evaluate and confirm the desired value is the result
    ·
      --same structure as first case
      simp at hb
      have hn: f 1 = 0 := by
        omega
      unfold DeutschInput DeutschCircuit OracleGate FirstBitMustBeOne
      simp [QuantumCircuit.run, Matrix.mul_apply, Fin.sum_univ_four, Matrix.kron_apply, getBit, Fin.divNat, hadamard, boolToFin2, Nat.testBit, Fin.modNat, hb, hn, Matrix.one_apply]
      field_simp
      norm_num

--same for constant functions
theorem DeutschCorrectOnConstant (f : Fin 2 → Fin 2) (h: IsConstant f) : FirstBitMustBeZero ((DeutschCircuit f).run DeutschInput) := by
  --same proof structure as DeutSchCorrectOnBalanced
    generalize hb : f 0 = b
    fin_cases b
    ·
      simp at hb
      have hn: f 1 = 0 := by
        omega
      unfold DeutschInput DeutschCircuit OracleGate FirstBitMustBeZero
      simp [QuantumCircuit.run, Matrix.mul_apply, Fin.sum_univ_four, Matrix.kron_apply, getBit, Fin.divNat, hadamard, boolToFin2, Nat.testBit, Fin.modNat, hb, hn, Matrix.one_apply]
      field_simp
      norm_num
    ·
        simp at hb
        have hn: f 1 = 1 := by omega
        unfold DeutschInput FirstBitMustBeZero QuantumCircuit.run DeutschCircuit OracleGate
        simp [QuantumCircuit.run, hadamard, getBit, boolToFin2, Nat.testBit, Matrix.mul_apply, Fin.divNat, Matrix.one_apply, Fin.modNat, Fin.sum_univ_four, hb, hn]
        field_simp
        norm_num
