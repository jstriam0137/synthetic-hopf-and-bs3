{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayBinaryRectangleDegree where

-- At fixed internal degree d, every actual Milnor tensor monomial
-- lies in the one finite d-by-d generator/bit rectangle, at every
-- tensor arity.  Both bounds are proved from the actual grading, so
-- fixed-degree comparison never needs an external support assumption.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order
  using (_≤_; _<_; zero-≤; ≤-refl; ≤-reflexive; ≤-trans; suc-≤-suc;
    ≤-+-≤; ≤SumLeft; isProp≤; ≤<-trans)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rectangle
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayMonomialReconstruction as Reconstruction
import HopfInvariantOne.Algebra.MilnorInternalGrading as Grading

index-below-xiDegree : (n : ℕ) → n ≤ Grading.xiDegree n
index-below-xiDegree zero = ≤-refl
index-below-xiDegree (suc n) = suc-≤-suc (≤-trans (index-below-xiDegree n) ≤SumLeft)

twoPower-positive : (n : ℕ) → 1 ≤ CF.twoPower n
twoPower-positive zero = ≤-refl
twoPower-positive (suc n) = ≤-trans (twoPower-positive n) ≤SumLeft

degree-below-power : (d : ℕ) → d < CF.twoPower d
degree-below-power zero = ≤-refl
degree-below-power (suc d) =
  subst (_≤ CF.twoPower d + CF.twoPower d) (Nat.+-comm (suc d) 1)
    (≤-+-≤ (degree-below-power d) (twoPower-positive d))

module Bounds (arity : ℕ) where
  module W = Weight.Construction arity
  module G = Grading.At arity
  open W using (Variable; supportBound)
  open W.M using (Monomial; multiplicity; indicator)

  supportBound≤degree : (m : Monomial) → supportBound m ≤ G.G.degree m
  supportBound≤degree = FCM.ElimProp.f {B = λ m → supportBound m ≤ G.G.degree m} isProp≤
    (λ v → index-below-xiDegree (suc (v .snd))) ≤-refl
    (λ first second → ≤-+-≤ first second)

  indicator≤one : (v w : Variable) → indicator v w ≤ 1
  indicator≤one v w = cases (W.variable-discrete v w)
    where
    cases : Dec (v ≡ w) → indicator v w ≤ 1
    cases (yes equal) = ≤-reflexive
      (cong (indicator v) (sym equal) ∙ W.M.indicator-self v)
    cases (no different) = subst (_≤ 1) (sym (W.M.indicator-other v w different)) zero-≤

  multiplicity≤degree : (v : Variable) (m : Monomial) → multiplicity v m ≤ G.G.degree m
  multiplicity≤degree v = FCM.ElimProp.f {B = λ m → multiplicity v m ≤ G.G.degree m} isProp≤
    (λ w → ≤-trans (indicator≤one v w) (suc-≤-suc zero-≤)) ≤-refl
    (λ first second → ≤-+-≤ first second)

  bounded-at-degree : (d : ℕ) (m : Monomial) → G.G.degree m ≤ d
    → Rectangle.Construction.Bounded arity d d m
  bounded-at-degree d m below .fst v above = W.outside-support m v
    (≤-trans (supportBound≤degree m) (≤-trans below above))
  bounded-at-degree d m below .snd slot i =
    ≤<-trans (≤-trans (multiplicity≤degree (slot , F.toℕ i) m) below)
      (degree-below-power d)

module Formula (arity generators bits : ℕ) where
  module W = Weight.Construction arity
  module G = Grading.At arity
  module R = Rectangle.Construction arity generators bits
  module M = Reconstruction.Construction arity
  open W.M using (Monomial; power)
  open R using (Rows; encode; encodeRow)

  degree-productFin : (n : ℕ) (f : F.Fin n → Monomial)
    → G.G.degree (M.productFin n f) ≡ Weight.sumFin n (λ i → G.G.degree (f i))
  degree-productFin zero f = refl
  degree-productFin (suc n) f = cong (G.G.degree (f F.zero) +_)
    (degree-productFin n (λ i → f (F.suc i)))

  degree-power : (m : Monomial) (e : ℕ) → G.G.degree (power m e) ≡ e · G.G.degree m
  degree-power m zero = refl
  degree-power m (suc e) = cong (G.G.degree m +_) (degree-power m e)

  rowDegree : Rows → ℕ
  rowDegree rows = Weight.sumFin arity (λ slot → Weight.sumFin generators
    (λ i → Grading.xiDegree (suc (F.toℕ i)) · Bits.bitValue (rows slot i)))

  degree-row : (slot : F.Fin arity) (row : F.Fin generators → Bits.Mask bits)
    → G.G.degree (encodeRow slot row) ≡ Weight.sumFin generators
      (λ i → Grading.xiDegree (suc (F.toℕ i)) · Bits.bitValue (row i))
  degree-row slot row = degree-productFin generators
      (λ i → power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i)))
    ∙ Weight.sumFin-cong generators
      (λ i → G.G.degree (power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i))))
      (λ i → Grading.xiDegree (suc (F.toℕ i)) · Bits.bitValue (row i))
      (λ i → degree-power FCM.⟦ slot , F.toℕ i ⟧ (Bits.bitValue (row i))
        ∙ Nat.·-comm (Bits.bitValue (row i)) (Grading.xiDegree (suc (F.toℕ i))))

  degree-encoded : (rows : Rows) → G.G.degree (encode rows) ≡ rowDegree rows
  degree-encoded rows = degree-productFin arity (λ slot → encodeRow slot (rows slot))
    ∙ Weight.sumFin-cong arity (λ slot → G.G.degree (encodeRow slot (rows slot)))
      (λ slot → Weight.sumFin generators
        (λ i → Grading.xiDegree (suc (F.toℕ i)) · Bits.bitValue (rows slot i)))
      (λ slot → degree-row slot (rows slot))

module AtDegree (arity d : ℕ) where
  module G = Grading.At arity
  module R = Rectangle.Construction arity d d
  module Form = Formula arity d d
  module B = Bounds arity

  -- This stronger version also covers the whole interval of degrees ≤d.
  reconstruct-below : (m : G.G.Monomial) → G.G.degree m ≤ d → R.encode (R.decode m) ≡ m
  reconstruct-below m below = R.encode-decode m (B.bounded-at-degree d m below)

  reconstruct : (m : G.G.Monomial) → G.G.degree m ≡ d → R.encode (R.decode m) ≡ m
  reconstruct m equal = reconstruct-below m (≤-reflexive equal)

  degree-of-decoded : (m : G.G.Monomial) → G.G.degree m ≤ d → Form.rowDegree (R.decode m) ≡ G.G.degree m
  degree-of-decoded m below = sym (Form.degree-encoded (R.decode m))
    ∙ cong G.G.degree (reconstruct-below m below)

  exact-degree-equivalence : (Σ[ rows ∈ R.Rows ] Form.rowDegree rows ≡ d)
    ≃ (Σ[ m ∈ G.G.Monomial ] G.G.degree m ≡ d)
  exact-degree-equivalence = isoToEquiv (iso
    (λ row → R.encode (row .fst) , Form.degree-encoded (row .fst) ∙ row .snd)
    (λ mon → R.decode (mon .fst) , degree-of-decoded (mon .fst) (≤-reflexive (mon .snd)) ∙ mon .snd)
    (λ mon → Σ≡Prop (λ _ → Nat.isSetℕ _ _) (reconstruct (mon .fst) (mon .snd)))
    (λ row → Σ≡Prop (λ _ → Nat.isSetℕ _ _) (R.decode-encode (row .fst))))
