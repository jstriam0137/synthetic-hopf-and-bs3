{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RealizeOdd where

-- Every chosen generator has odd Hopf parity. A character vanishing
-- on the image of 1 would vanish on the given Hopf projection too.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (·-identityʳ; snotz)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as E
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Residues using (reduce)
open import StemSeven.Client using (Projection; SphereFibre; K; G; AtOne; bridge; χ)
open import StemSeven.Stable using (from-spectrum)
import StemSeven.Reduction as R
import StemSeven.Parity as P

private
  one : Fin 240
  one = 1 , tt
  abstract
    coordinate : (i : Fin 240) → pos (fst i) ℤ[ ℤGroup/ 240 ]· one ≡ i
    coordinate i = toℕ-injective {k = 240} (reduce 239 one (fst i)
      ∙ cong (_mod 240) (·-identityʳ (fst i))
      ∙ <→mod≡id (fst i) 240 (<ᵗ→< {n = fst i} {m = 240} (snd i)))

    nonzero : (A : Group₀) (d : GroupHom A (ℤGroup/ 2)) (u : fst A) → fst d u ≡ fone →
      (e : GroupEquiv (ℤGroup/ 240) A) → fst d (fst (fst e) one) ≡ fone
    nonzero A d u hit e = ℤ/2-elim {A = λ x → (x ≡ fzero → E.⊥) → x ≡ fone}
      (λ n → E.rec (n refl)) (λ _ → refl) (fst f one) nz
      where
      f : GroupHom (ℤGroup/ 240) (ℤGroup/ 2)
      f = compGroupHom (GroupEquiv→GroupHom e) d
      i : Fin 240
      i = invEq (fst e) u
      nz : fst f one ≡ fzero → E.⊥
      nz z = snotz (cong fst (sym hit ∙ cong (fst d) (sym (secEq (fst e) u))
        ∙ cong (fst f) (sym (coordinate i)) ∙ homPresℤ· f one (pos (fst i))
        ∙ cong (pos (fst i) ℤ[ ℤGroup/ 2 ]·_) z ∙ rUnitℤ· (ℤGroup/ 2) (pos (fst i))))

abstract
  odd : (h : Projection) → SphereFibre h → (v : fst K) → AtOne K v →
    fst χ (invEq (fst bridge) v) ≡ fone
  odd h s v (e , p) = cong (λ w → fst χ (invEq (fst bridge) w)) (sym p)
    ∙ nonzero G χ (R.On.x h s) (P.On.hit h s) (from-spectrum e)
