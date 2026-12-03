{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleFiberFlatMonomial where

-- Flattening the rectangle preserves the literal element of the free
-- commutative monoid, including the order-independent cup powers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FCM
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeRectangles as R
import HopfInvariantOne.Algebra.FiniteSumRectangle as Sum
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin; sumFin-cong)
import HopfInvariantOne.Serre.BorelAdmissibleFactors as Factors

import HopfInvariantOne.Algebra.SquarefreeMonomialProduct as WordProduct

module At (k D : ℕ) where
  module A = Factors.At k D using (count; index; module S; module B; module G)
  module B = A.B
  Monomial = B.M.Monomial
  pick : Bool → Monomial → Monomial
  pick false x = FCM.ε
  pick true x = x
  open WordProduct.At B.V public using (product)
  as-finite : ∀ {l} (m : Mask l) (f : F.Fin l → Monomial) →
    product m f ≡ B.product l (λ i → pick (R.lookup l m i) (f i))
  as-finite {zero} tt f = refl
  as-finite {suc l} (false , m) f = as-finite m (λ j → f (F.suc j)) ∙ sym (FCM.identityₗ _)
  as-finite {suc l} (true , m) f = cong (f F.zero FCM.·_) (as-finite m (λ j → f (F.suc j)))
  factor : F.Fin A.count → Monomial
  factor i = A.S.factor (B.C.label (invEq A.index i .fst)) (F.toℕ (invEq A.index i .snd))
  actual : Mask A.count → Monomial
  actual m = product m factor
  private
    row : ∀ {l} v a (m : Mask l) → product m (λ j → A.S.factor v (F.toℕ j + a)) ≡ A.S.row v a m
    row {zero} v a tt = refl
    row {suc l} v a (false , m) = cong (product m) (funExt λ j → cong (A.S.factor v) (sym (+-suc (F.toℕ j) a))) ∙ row v (suc a) m
    row {suc l} v a (true , m) = cong (A.S.factor v a FCM.·_) (cong (product m) (funExt λ j → cong (A.S.factor v) (sym (+-suc (F.toℕ j) a))) ∙ row v (suc a) m)
    rectangle : (f : F.Fin A.count → Monomial) →
      B.product B.C.size (λ i → B.product D (λ j → f (A.index .fst (i , j)))) ≡ B.product A.count f
    rectangle f = B.E.multiplicity-extensional _ _ λ v →
      B.extent (B.M.multiplicity v) refl (λ _ _ → refl) B.C.size _
      ∙ sumFin-cong B.C.size _ _ (λ i → B.extent (B.M.multiplicity v) refl (λ _ _ → refl) D _)
      ∙ Sum.Rectangle.flatten A.index (λ i → B.M.multiplicity v (f i))
      ∙ sym (B.extent (B.M.multiplicity v) refl (λ _ _ → refl) A.count f)
  corresponds : (m : Mask A.count) → actual m ≡ B.encode (A.G.unpack m)
  corresponds m = as-finite m factor ∙ sym (rectangle f) ∙ cong (B.product B.C.size) (funExt rows) ∙ A.S.product-compute (A.G.unpack m)
    where
    f : F.Fin A.count → Monomial
    f i = pick (R.lookup A.count m i) (factor i)
    rows : (i : F.Fin B.C.size) → B.product D (λ j → f (A.index .fst (i , j))) ≡ A.S.row (B.C.label i) 0 (A.G.unpack m i)
    rows i = cong (B.product D) (funExt λ j → cong₂ pick (sym (A.G.lookup-unpack m i j))
      (cong (λ z → A.S.factor (B.C.label (z .fst)) (F.toℕ (z .snd))) (retEq A.index (i , j))
        ∙ cong (A.S.factor (B.C.label i)) (sym (+-zero (F.toℕ j)))))
      ∙ sym (as-finite (A.G.unpack m i) (λ j → A.S.factor (B.C.label i) (F.toℕ j + 0))) ∙ row (B.C.label i) 0 (A.G.unpack m i)
