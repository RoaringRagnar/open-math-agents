from pathlib import Path
root=Path(__file__).resolve().parent
hist=[tuple(map(int,row.split())) for row in (root/'a146123-shapes.dat').read_text().splitlines()]
assert len(hist)==len({row[:4] for row in hist})==483
p=root/'CensusCertificate.lean'
def tree(h):
 if len(h)==1:
  r,c,a,b,v=h[0]
  return f'{v} * gaps t {r} {a} * gaps t {c} {b}'
 mid=len(h)//2
 return '('+tree(h[:mid])+' +\n    '+tree(h[mid:])+')'
s='''import OMAReductions.R_oeis_a146123_R1

namespace A146123Census

/-- Distribute t slots around r occupied positions with g specified nonempty gaps. -/
def gaps (t r g : ℕ) : ℕ :=
  if g = 0 then (if t = r then 1 else 0)
  else if r+g ≤ t then (t-r-1).choose (g-1) else 0

/-- Weighted finite histogram obtained by enumerating compressed boards.
Its numerical evaluation is certified below. Identifying it with the number
of boards requires a separate combinatorial proof. -/
def census (t : ℕ) : ℕ :=
    '''+tree(sorted(hist))+'''

def terms : List ℕ := [540,4120,12188,31000,67216,129464,228136,375388,585140,873076,1256644]

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

theorem census_values (i : Fin 11) : census i.val = terms.getD i.val 0 := by
  fin_cases i <;> decide

/-- The remaining obligation is exactly the identification of the board count
with the weighted histogram at the eleven required sizes. -/
theorem step_iff : OMA.R_oeis_a146123_R1.H2 ↔
    ∀ n, 6 ≤ n → n ≤ 16 → OMA.S_oeis_a146123.a n = census (n-6) := by
  constructor
  · intro h n hl hu
    have target := h n hl hu
    have matchCount := SquareWindows.source_row_count (n := n) (by omega)
    rw [matchCount, census_values (⟨n-6, by omega⟩ : Fin 11)]
    exact target
  · intro h n hl hu
    have matchCount := SquareWindows.source_row_count (n := n) (by omega)
    have value := h n hl hu
    rw [matchCount, census_values (⟨n-6, by omega⟩ : Fin 11)] at value
    exact value

#print axioms census_values
#print axioms step_iff
end A146123Census
'''
p.write_text(s)
