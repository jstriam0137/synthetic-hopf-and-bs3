{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NativeBarActionDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as A
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as P

-- State the chain equation directly at the two public native differentials.
module At (range : G.Cutoffs) (s a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) where
  private
    r = suc a + t
    F : ℕ → ℕ → AbGroup ℓ-zero
    F d n = Bar.In.free-leading range d n
    act : (n : ℕ) → AbGroupHom (F t n) (F r n)
    act n = A.At.action range a θ t n
    d : (j : ℕ) → AbGroupHom (F j (suc s)) (F j s)
    d j = Bar.In.differential range j s
    module S = Bar.In range t using (B; boundary)
    module T = Bar.In range r using (B; boundary; positive-leading; on-positive)
    module M = A.At range a θ t using (prefix; merge; merge-boundary)
    module H (n : ℕ) = AbGroupStr (T.B n .snd) using (_+_; +Assoc; +Comm)
    first : (n : ℕ) (z : F t n .fst) → T.B (suc n) .fst
    first n (x , y) = H._+_ (suc n) (M.prefix n .fst x) (M.merge n .fst y)
    form : (n : ℕ) (z : F t n .fst) → act n .fst z ≡ T.positive-leading n .fst (first n z)
    form n (x , y) = refl
    sum : (x : S.B (suc s) .fst) (y : S.B (suc (suc s)) .fst) →
      T.boundary (suc s) .fst (first (suc s) (x , y)) ≡ first s (d t .fst (x , y))
    sum x y = IsGroupHom.pres· (T.boundary (suc s) .snd) (M.prefix (suc s) .fst x) (M.merge (suc s) .fst y)
      ∙ cong₂ (H._+_ (suc s)) (P.At.Prefix.Boundary.decompose range a θ s t x) (M.merge-boundary s y)
      ∙ cong (λ z → H._+_ (suc s) z v) (H.+Comm (suc s) (M.merge s .fst x) u)
      ∙ sym (H.+Assoc (suc s) u (M.merge s .fst x) v)
      ∙ cong (H._+_ (suc s) u) (sym (IsGroupHom.pres· (M.merge s .snd) x (S.boundary (suc s) .fst y)))
      where
      u = M.prefix s .fst (S.boundary s .fst x)
      v = M.merge s .fst (S.boundary (suc s) .fst y)
  abstract
    commutes : (x : F t (suc s) .fst) → d r .fst (act (suc s) .fst x) ≡ act s .fst (d t .fst x)
    commutes (x , y) = cong (d r .fst) (form (suc s) (x , y)) ∙ T.on-positive s (first (suc s) (x , y))
      ∙ cong (T.positive-leading s .fst) (sum x y) ∙ sym (form s (d t .fst (x , y)))
