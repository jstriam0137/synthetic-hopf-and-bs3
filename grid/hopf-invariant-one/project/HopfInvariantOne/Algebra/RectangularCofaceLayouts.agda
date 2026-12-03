{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularCofaceLayouts where

-- The ordered placement of every genuine coface is a single unit
-- insertion or a single split, after zero or more unchanged slots.
-- The rectangular primitive polynomial is exactly the sum of the
-- fully assembled target tensor monomials under that placement.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as Fin
import Cubical.HITs.FreeComMonoids.Base as FCM
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rectangle
import HopfInvariantOne.Algebra.RectangularPartitionSums as Sums
import HopfInvariantOne.Algebra.RectangularPrimitiveSlots as Slots

data Layout : ℕ → Type₀ where
  insert : {n : ℕ} → Layout n
  split : {n : ℕ} → Layout (suc n)
  retain : {n : ℕ} → Layout n → Layout (suc n)

place : {n : ℕ} → Layout n → Fin.Fin n → MC.SlotImage (Fin.Fin (suc n))
place insert s = MC.singleSlot (Fin.suc s)
place split Fin.zero = MC.splitSlot Fin.zero Fin.one
place split (Fin.suc s) = MC.singleSlot (Fin.suc (Fin.suc s))
place (retain l) Fin.zero = MC.singleSlot Fin.zero
place (retain l) (Fin.suc s) = MC.mapSlotImage Fin.suc (place l s)

layout : (n : ℕ) → Fin.Fin (suc (suc n)) → Layout n
layout n Fin.zero = insert
layout zero (Fin.suc Fin.zero) = insert
layout (suc n) (Fin.suc Fin.zero) = split
layout (suc n) (Fin.suc (Fin.suc i)) = retain (layout n (Fin.suc i))

place-agrees : (n : ℕ) (p : Fin.Fin (suc (suc n))) (s : Fin.Fin n)
  → place (layout n p) s ≡ Full.placement p s
place-agrees n Fin.zero s = refl
place-agrees (suc n) (Fin.suc Fin.zero) Fin.zero = refl
place-agrees (suc n) (Fin.suc Fin.zero) (Fin.suc s) = refl
place-agrees (suc n) (Fin.suc (Fin.suc i)) Fin.zero = refl
place-agrees (suc n) (Fin.suc (Fin.suc i)) (Fin.suc s) =
  cong (MC.mapSlotImage Fin.suc) (place-agrees n (Fin.suc i) s)

cons : {ℓ : Level} {X : Type ℓ} {n : ℕ} → X → (Fin.Fin n → X) → Fin.Fin (suc n) → X
cons a xs Fin.zero = a
cons a xs (Fin.suc i) = xs i

module Construction {ℓ : Level} (R : CommRing ℓ) (g b : ℕ) where
  module E = Sums.Construction R
  private module S = CommRingStr (R .snd)
  Row = Fin.Fin g → Bits.Mask b
  Rows : ℕ → Type₀
  Rows n = Fin.Fin n → Row
  emptyRow : Row
  emptyRow _ = Bits.emptyMask b

  image : {n : ℕ} → (Fin.Fin n → Row → R .fst) → MC.SlotImage (Fin.Fin n) → Row → R .fst
  image value (MC.singleSlot t) row = value t row
  image value (MC.splitSlot l r) row = E.partition g b row (λ a d → S._·_ (value l a) (value r d))

  private
    image-shift : {n : ℕ} (value : Fin.Fin (suc n) → Row → R .fst) (im : MC.SlotImage (Fin.Fin n)) (r : Row)
      → image value (MC.mapSlotImage Fin.suc im) r ≡ image (λ t → value (Fin.suc t)) im r
    image-shift value (MC.singleSlot t) r = refl
    image-shift value (MC.splitSlot l t) r = refl

  terms : {n : ℕ} → Layout n → Rows n → (Rows (suc n) → R .fst) → R .fst
  terms insert rows f = f (cons emptyRow rows)
  terms split rows f = E.partition g b (rows Fin.zero)
    (λ a d → f (cons a (cons d (λ i → rows (Fin.suc i)))))
  terms (retain l) rows f = terms l (λ i → rows (Fin.suc i)) (λ out → f (cons (rows Fin.zero) out))

  terms-cong : {n : ℕ} (l : Layout n) (rows : Rows n) (f h : Rows (suc n) → R .fst)
    → ((out : Rows (suc n)) → f out ≡ h out) → terms l rows f ≡ terms l rows h
  terms-cong insert rows f h same = same (cons emptyRow rows)
  terms-cong split rows f h same = E.congruence g b (rows Fin.zero) _ _
    (λ a d → same (cons a (cons d (λ i → rows (Fin.suc i)))))
  terms-cong (retain l) rows f h same = terms-cong l (λ i → rows (Fin.suc i)) _ _
    (λ out → same (cons (rows Fin.zero) out))

  terms-scale : {n : ℕ} (l : Layout n) (rows : Rows n) (x : R .fst) (f : Rows (suc n) → R .fst)
    → S._·_ x (terms l rows f) ≡ terms l rows (λ out → S._·_ x (f out))
  terms-scale insert rows x f = refl
  terms-scale split rows x f = E.scale g b (rows Fin.zero) x _
  terms-scale (retain l) rows x f = terms-scale l (λ i → rows (Fin.suc i)) x (λ out → f (cons (rows Fin.zero) out))

  assembled : {n : ℕ} (l : Layout n) (rows : Rows n) (value : Fin.Fin (suc n) → Row → R .fst)
    → ((s : Fin.Fin (suc n)) → value s emptyRow ≡ S.1r)
    → E.productFin n (λ s → image value (place l s) (rows s))
      ≡ terms l rows (λ out → E.productFin (suc n) (λ t → value t (out t)))
  assembled {n} insert rows value unit = sym
    (cong (S._· E.productFin n (λ i → value (Fin.suc i) (rows i))) (unit Fin.zero) ∙ S.·IdL _)
  assembled {suc n} split rows value unit = S.·Comm (E.partition g b (rows Fin.zero) component) rest
    ∙ E.scale g b (rows Fin.zero) rest component
    ∙ E.congruence g b (rows Fin.zero) _ _ (λ a d → S.·Comm rest (component a d)
      ∙ sym (S.·Assoc (value Fin.zero a) (value Fin.one d) rest))
    where
    component : Row → Row → R .fst
    component a d = S._·_ (value Fin.zero a) (value Fin.one d)
    rest = E.productFin n (λ i → value (Fin.suc (Fin.suc i)) (rows (Fin.suc i)))
  assembled {suc n} (retain l) rows value unit =
    cong (S._·_ (value Fin.zero (rows Fin.zero)))
      (E.product-cong n _ _ (λ i → image-shift value (place l i) (rows (Fin.suc i)))
        ∙ assembled l (λ i → rows (Fin.suc i)) (λ t → value (Fin.suc t)) (λ t → unit (Fin.suc t)))
    ∙ terms-scale l (λ i → rows (Fin.suc i)) (value Fin.zero (rows Fin.zero)) _

module Actual (q g b : ℕ) (position : Fin.Fin (suc (suc q))) where
  module P = Slots.Construction q g b position
  module L = Construction P.T.Ring g b
  private module R = P.T.R

  private
    one-product : (n : ℕ) → P.E.productFin n (λ _ → R.1r) ≡ R.1r
    one-product zero = refl
    one-product (suc n) = cong (R._·_ R.1r) (one-product n) ∙ R.·IdL R.1r

    empty-value : (slot : Fin.Fin (suc q)) → P.slotValue slot L.emptyRow ≡ R.1r
    empty-value slot = sym (P.slot-product slot L.emptyRow)
      ∙ P.E.product-cong g _ (λ _ → R.1r) (λ i →
        cong (λ exp → P.T.P.monomial-value (P.T.W.M.power FCM.⟦ slot , Fin.toℕ i ⟧ exp)) (Bits.empty-value b))
      ∙ one-product g

    image-value : (im : MC.SlotImage (Fin.Fin (suc q))) (row : L.Row)
      → P.slotImage im row ≡ L.image P.slotValue im row
    image-value (MC.singleSlot t) row = refl
    image-value (MC.splitSlot l r) row = refl

  polynomial-terms : (rows : L.Rows q)
    → P.polynomial rows ≡ L.terms (layout q position) rows
        (λ out → P.T.P.monomial-value (P.Target.encode out))
  polynomial-terms rows = P.E.product-cong q _ _ (λ s →
    image-value (Full.placement position s) (rows s)
      ∙ cong (λ im → L.image P.slotValue im (rows s)) (sym (place-agrees q position s)))
    ∙ L.assembled (layout q position) rows P.slotValue empty-value
    ∙ L.terms-cong (layout q position) rows _ _ (λ out → P.value-product (suc q)
      (λ t → P.Target.encodeRow t (out t)))
