{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorConcatenation where

-- Ordered concatenation of arbitrary Milnor polynomial cochains and
-- the differential's derivation law. Tensor slots are never permuted.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupHom; AbGroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorCoassociativity as CA
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.CosimplicialDifferential as CD

left : (n m : ℕ) → F.Fin n → F.Fin (n +ℕ m)
left zero m ()
left (suc n) m F.zero = F.zero
left (suc n) m (F.suc s) = F.suc (left n m s)

right : (n m : ℕ) → F.Fin m → F.Fin (n +ℕ m)
right zero m s = s
right (suc n) m s = F.suc (right n m s)

-- Canonical embeddings into the shared successor target. These avoid
-- hiding an equality between n+(m+1) and (n+m)+1 in a type conversion.
left₊ : (n m : ℕ) → F.Fin n → F.Fin (suc (n +ℕ m))
left₊ zero m ()
left₊ (suc n) m F.zero = F.zero
left₊ (suc n) m (F.suc s) = F.suc (left₊ n m s)

right₊ : (n m : ℕ) → F.Fin (suc m) → F.Fin (suc (n +ℕ m))
right₊ zero m s = s
right₊ (suc n) m s = F.suc (right₊ n m s)

leftFace : (n m : ℕ) → F.Fin (suc n) → F.Fin (suc (suc (n +ℕ m)))
leftFace n m = left₊ (suc n) m

rightFace : (n m : ℕ) → F.Fin (suc m) → F.Fin (suc (suc (n +ℕ m)))
rightFace n m = right₊ (suc n) m

private
  map-id : {S : Type₀} (i : MC.SlotImage S) → MC.mapSlotImage (λ s → s) i ≡ i
  map-id (MC.singleSlot s) = refl
  map-id (MC.splitSlot l r) = refl

  map-left-shift : (n m : ℕ) (i : MC.SlotImage (F.Fin (suc n)))
    → MC.mapSlotImage F.suc (MC.mapSlotImage (left (suc n) m) i)
      ≡ MC.mapSlotImage (left (suc (suc n)) m) (MC.mapSlotImage F.suc i)
  map-left-shift n m (MC.singleSlot s) = refl
  map-left-shift n m (MC.splitSlot l r) = refl

  map-right-shift : (n m : ℕ) (i : MC.SlotImage (F.Fin (suc m)))
    → MC.mapSlotImage F.suc (MC.mapSlotImage (right₊ n m) i)
      ≡ MC.mapSlotImage (right₊ (suc n) m) i
  map-right-shift n m (MC.singleSlot s) = refl
  map-right-shift n m (MC.splitSlot l r) = refl

left-left-slots : (n m : ℕ) (i : F.Fin (suc n)) (s : F.Fin n)
  → Full.placement (leftFace n m i) (left n m s)
    ≡ MC.mapSlotImage (left (suc n) m) (Full.placement (F.weakenFin i) s)
left-left-slots zero m i ()
left-left-slots (suc n) m F.zero F.zero = refl
left-left-slots (suc n) m F.one F.zero = refl
left-left-slots (suc n) m (F.suc (F.suc i)) F.zero = refl
left-left-slots (suc n) m F.zero (F.suc s) = refl
left-left-slots (suc n) m (F.suc i) (F.suc s) =
  cong (MC.mapSlotImage F.suc) (left-left-slots n m i s)
  ∙ map-left-shift n m (Full.placement (F.weakenFin i) s)

left-right-slots : (n m : ℕ) (i : F.Fin (suc n)) (s : F.Fin m)
  → Full.placement (leftFace n m i) (right n m s) ≡ MC.singleSlot (right (suc n) m s)
left-right-slots zero m F.zero s = refl
left-right-slots (suc n) m F.zero s = refl
left-right-slots (suc n) m (F.suc i) s =
  cong (MC.mapSlotImage F.suc) (left-right-slots n m i s)

right-left-slots : (n m : ℕ) (j : F.Fin (suc m)) (s : F.Fin n)
  → Full.placement (rightFace n m j) (left n m s) ≡ MC.singleSlot (left₊ n m s)
right-left-slots zero m j ()
right-left-slots (suc n) m j F.zero = refl
right-left-slots (suc n) m j (F.suc s) =
  cong (MC.mapSlotImage F.suc) (right-left-slots n m j s)

right-right-slots : (n m : ℕ) (j : F.Fin (suc m)) (s : F.Fin m)
  → Full.placement (rightFace n m j) (right n m s)
    ≡ MC.mapSlotImage (right₊ n m) (Full.placement (F.suc j) s)
right-right-slots zero m j s = sym (map-id (Full.placement (F.suc j) s))
right-right-slots (suc n) m j s =
  cong (MC.mapSlotImage F.suc) (right-right-slots n m j s)
  ∙ map-right-shift n m (Full.placement (F.suc j) s)

last-placement : (n : ℕ) (s : F.Fin n)
  → Full.placement (F.fromℕ (suc n)) s ≡ MC.singleSlot (F.weakenFin s)
last-placement zero ()
last-placement (suc n) F.zero = refl
last-placement (suc n) (F.suc s) = cong (MC.mapSlotImage F.suc) (last-placement n s)

left-cut : (n m : ℕ) (s : F.Fin n)
  → left (suc n) m (F.weakenFin s) ≡ left₊ n m s
left-cut zero m ()
left-cut (suc n) m F.zero = refl
left-cut (suc n) m (F.suc s) = cong F.suc (left-cut n m s)

right-cut : (n m : ℕ) (s : F.Fin m) → right₊ n m (F.suc s) ≡ right (suc n) m s
right-cut zero m s = refl
right-cut (suc n) m s = cong F.suc (right-cut n m s)

leftHom : (n m : ℕ) → CommRingHom (Full.C n) (Full.C (n +ℕ m))
leftHom n m = M.renameSlots (left n m)

rightHom : (n m : ℕ) → CommRingHom (Full.C m) (Full.C (n +ℕ m))
rightHom n m = M.renameSlots (right n m)

left₊Hom : (n m : ℕ) → CommRingHom (Full.C n) (Full.C (suc (n +ℕ m)))
left₊Hom n m = M.renameSlots (left₊ n m)

right₊Hom : (n m : ℕ) → CommRingHom (Full.C (suc m)) (Full.C (suc (n +ℕ m)))
right₊Hom n m = M.renameSlots (right₊ n m)

concatenate : (n m : ℕ) → Full.C n .fst → Full.C m .fst → Full.C (n +ℕ m) .fst
concatenate n m a b = CommRingStr._·_ (Full.C (n +ℕ m) .snd)
  (leftHom n m .fst a) (rightHom n m .fst b)

concatenateRightSuc : (n m : ℕ) → Full.C n .fst → Full.C (suc m) .fst
  → Full.C (suc (n +ℕ m)) .fst
concatenateRightSuc n m a b = CommRingStr._·_ (Full.C (suc (n +ℕ m)) .snd)
  (left₊Hom n m .fst a) (right₊Hom n m .fst b)

module Renaming {S T : Type₀} (ren : S → T) where
  module Source = M.Slots S
  module Target = M.Slots T
  module SourceImage = MC.SlotInterpretation S
  module TargetImage = MC.SlotInterpretation T
  module H = CA.HomConvolution (M.TensorRing T) (CP.two-zero (T × ℕ))
    (M.renameSlots ren)
  module Cong = CA.ConvolutionCongruence (M.TensorRing T) (CP.two-zero (T × ℕ))

  ξ-image : (s : S) (k : ℕ)
    → M.renameSlots ren .fst (Source.ξ s k) ≡ Target.ξ (ren s) k
  ξ-image s zero = refl
  ξ-image s (suc k) = refl

  delta-image : (l r : S) (k : ℕ)
    → M.renameSlots ren .fst (Source.deltaGenerator l r k)
      ≡ Target.deltaGenerator (ren l) (ren r) k
  delta-image l r k = H.delta-image l r k
    ∙ Cong.convolution-cong
      (λ i → M.renameSlots ren .fst (Source.ξ l i))
      (λ j → M.renameSlots ren .fst (Source.ξ r j))
      (Target.ξ (ren l)) (Target.ξ (ren r))
      (ξ-image l) (ξ-image r) k
    ∙ sym (CA.InSlots.delta-convolution T (ren l) (ren r) k)

  image : (i : MC.SlotImage S) (k : ℕ)
    → M.renameSlots ren .fst (SourceImage.interpretImage i k)
      ≡ TargetImage.interpretImage (MC.mapSlotImage ren i) k
  image (MC.singleSlot s) = ξ-image s
  image (MC.splitSlot l r) = delta-image l r

hom-agreement : {n m : ℕ} (f g : CommRingHom (Full.C n) (Full.C m))
  → ((s : F.Fin n) (k : ℕ) → f .fst (M.Slots.ξ (F.Fin n) s k)
      ≡ g .fst (M.Slots.ξ (F.Fin n) s k))
  → (p : Full.C n .fst) → f .fst p ≡ g .fst p
hom-agreement f g generators = CP.hom-agreement f g
  (λ { false → IsCommRingHom.pres0 (f .snd) ∙ sym (IsCommRingHom.pres0 (g .snd))
     ; true → IsCommRingHom.pres1 (f .snd) ∙ sym (IsCommRingHom.pres1 (g .snd)) })
  (λ { (s , k) → generators s (suc k) })

left-left : (n m : ℕ) (i : F.Fin (suc n)) (a : Full.C n .fst)
  → Full.face (n +ℕ m) (leftFace n m i) .fst (leftHom n m .fst a)
    ≡ leftHom (suc n) m .fst (Full.face n (F.weakenFin i) .fst a)
left-left n m i = hom-agreement
  (Full.face (n +ℕ m) (leftFace n m i) ∘cr leftHom n m)
  (leftHom (suc n) m ∘cr Full.face n (F.weakenFin i))
  (λ s k → cong (Full.face (n +ℕ m) (leftFace n m i) .fst)
      (Renaming.ξ-image (left n m) s k)
    ∙ Full.Coface.ξ-image (leftFace n m i) (left n m s) k
    ∙ cong (λ z → MC.SlotInterpretation.interpretImage (F.Fin (suc (n +ℕ m))) z k)
        (left-left-slots n m i s)
    ∙ sym (Renaming.image (left (suc n) m) (Full.placement (F.weakenFin i) s) k)
    ∙ cong (leftHom (suc n) m .fst) (sym (Full.Coface.ξ-image (F.weakenFin i) s k)))

left-right : (n m : ℕ) (i : F.Fin (suc n)) (b : Full.C m .fst)
  → Full.face (n +ℕ m) (leftFace n m i) .fst (rightHom n m .fst b)
    ≡ rightHom (suc n) m .fst b
left-right n m i = hom-agreement
  (Full.face (n +ℕ m) (leftFace n m i) ∘cr rightHom n m)
  (rightHom (suc n) m)
  (λ s k → cong (Full.face (n +ℕ m) (leftFace n m i) .fst)
      (Renaming.ξ-image (right n m) s k)
    ∙ Full.Coface.ξ-image (leftFace n m i) (right n m s) k
    ∙ cong (λ z → MC.SlotInterpretation.interpretImage (F.Fin (suc (n +ℕ m))) z k)
        (left-right-slots n m i s)
    ∙ sym (Renaming.ξ-image (right (suc n) m) s k))

right-left : (n m : ℕ) (j : F.Fin (suc m)) (a : Full.C n .fst)
  → Full.face (n +ℕ m) (rightFace n m j) .fst (leftHom n m .fst a)
    ≡ left₊Hom n m .fst a
right-left n m j = hom-agreement
  (Full.face (n +ℕ m) (rightFace n m j) ∘cr leftHom n m) (left₊Hom n m)
  (λ s k → cong (Full.face (n +ℕ m) (rightFace n m j) .fst)
      (Renaming.ξ-image (left n m) s k)
    ∙ Full.Coface.ξ-image (rightFace n m j) (left n m s) k
    ∙ cong (λ z → MC.SlotInterpretation.interpretImage (F.Fin (suc (n +ℕ m))) z k)
        (right-left-slots n m j s)
    ∙ sym (Renaming.ξ-image (left₊ n m) s k))

right-right : (n m : ℕ) (j : F.Fin (suc m)) (b : Full.C m .fst)
  → Full.face (n +ℕ m) (rightFace n m j) .fst (rightHom n m .fst b)
    ≡ right₊Hom n m .fst (Full.face m (F.suc j) .fst b)
right-right n m j = hom-agreement
  (Full.face (n +ℕ m) (rightFace n m j) ∘cr rightHom n m)
  (right₊Hom n m ∘cr Full.face m (F.suc j))
  (λ s k → cong (Full.face (n +ℕ m) (rightFace n m j) .fst)
      (Renaming.ξ-image (right n m) s k)
    ∙ Full.Coface.ξ-image (rightFace n m j) (right n m s) k
    ∙ cong (λ z → MC.SlotInterpretation.interpretImage (F.Fin (suc (n +ℕ m))) z k)
        (right-right-slots n m j s)
    ∙ sym (Renaming.image (right₊ n m) (Full.placement (F.suc j) s) k)
    ∙ cong (right₊Hom n m .fst) (sym (Full.Coface.ξ-image (F.suc j) s k)))

left-at-cut : (n m : ℕ) (a : Full.C n .fst)
  → leftHom (suc n) m .fst (Full.face n (F.fromℕ (suc n)) .fst a)
    ≡ left₊Hom n m .fst a
left-at-cut n m = hom-agreement
  (leftHom (suc n) m ∘cr Full.face n (F.fromℕ (suc n))) (left₊Hom n m)
  (λ s k → cong (leftHom (suc n) m .fst)
      (Full.Coface.ξ-image (F.fromℕ (suc n)) s k
       ∙ cong (λ z → MC.SlotInterpretation.interpretImage (F.Fin (suc n)) z k)
           (last-placement n s))
    ∙ Renaming.ξ-image (left (suc n) m) (F.weakenFin s) k
    ∙ cong (λ z → M.Slots.ξ (F.Fin (suc (n +ℕ m))) z k) (left-cut n m s)
    ∙ sym (Renaming.ξ-image (left₊ n m) s k))

right-at-cut : (n m : ℕ) (b : Full.C m .fst)
  → right₊Hom n m .fst (Full.face m F.zero .fst b) ≡ rightHom (suc n) m .fst b
right-at-cut n m = hom-agreement
  (right₊Hom n m ∘cr Full.face m F.zero) (rightHom (suc n) m)
  (λ s k → cong (right₊Hom n m .fst) (Full.Coface.ξ-image F.zero s k)
    ∙ Renaming.ξ-image (right₊ n m) (F.suc s) k
    ∙ cong (λ z → M.Slots.ξ (F.Fin (suc (n +ℕ m))) z k) (right-cut n m s)
    ∙ sym (Renaming.ξ-image (right (suc n) m) s k))

left-face-product : (n m : ℕ) (i : F.Fin (suc n))
  (a : Full.C n .fst) (b : Full.C m .fst)
  → Full.face (n +ℕ m) (leftFace n m i) .fst (concatenate n m a b)
    ≡ concatenate (suc n) m (Full.face n (F.weakenFin i) .fst a) b
left-face-product n m i a b = IsCommRingHom.pres·
  (Full.face (n +ℕ m) (leftFace n m i) .snd) (leftHom n m .fst a) (rightHom n m .fst b)
  ∙ cong₂ (CommRingStr._·_ (Full.C (suc (n +ℕ m)) .snd))
      (left-left n m i a) (left-right n m i b)

right-face-product : (n m : ℕ) (j : F.Fin (suc m))
  (a : Full.C n .fst) (b : Full.C m .fst)
  → Full.face (n +ℕ m) (rightFace n m j) .fst (concatenate n m a b)
    ≡ concatenateRightSuc n m a (Full.face m (F.suc j) .fst b)
right-face-product n m j a b = IsCommRingHom.pres·
  (Full.face (n +ℕ m) (rightFace n m j) .snd) (leftHom n m .fst a) (rightHom n m .fst b)
  ∙ cong₂ (CommRingStr._·_ (Full.C (suc (n +ℕ m)) .snd))
      (right-left n m j a) (right-right n m j b)

cut-equality : (n m : ℕ) (a : Full.C n .fst) (b : Full.C m .fst)
  → concatenate (suc n) m (Full.face n (F.fromℕ (suc n)) .fst a) b
    ≡ concatenateRightSuc n m a (Full.face m F.zero .fst b)
cut-equality n m a b = cong₂ (CommRingStr._·_ (Full.C (suc (n +ℕ m)) .snd))
  (left-at-cut n m a) (sym (right-at-cut n m b))

module SumPartition {ℓ} (G : AbGroup ℓ) where
  open AbGroupStr (G .snd)
  open CD.Summation G

  sum-partition : (n m : ℕ) (f : F.Fin (suc (n +ℕ m)) → G .fst)
    → sumFin (suc (n +ℕ m)) f
      ≡ sumFin n (λ i → f (left₊ n m i))
        + sumFin (suc m) (λ j → f (right₊ n m j))
  sum-partition zero m f = sym (+IdL (sumFin (suc m) f))
  sum-partition (suc n) m f =
    cong (f F.zero +_) (sum-partition n m (λ i → f (F.suc i)))
    ∙ +Assoc (f F.zero)
        (sumFin n (λ i → f (F.suc (left₊ n m i))))
        (sumFin (suc m) (λ j → f (F.suc (right₊ n m j))))

  sum-last : (n : ℕ) (f : F.Fin (suc n) → G .fst)
    → sumFin (suc n) f ≡ sumFin n (λ i → f (F.weakenFin i)) + f (F.fromℕ n)
  sum-last zero f = +IdR (f F.zero) ∙ sym (+IdL (f F.zero))
  sum-last (suc n) f = cong (f F.zero +_) (sum-last n (λ i → f (F.suc i)))
    ∙ +Assoc (f F.zero) (sumFin n (λ i → f (F.suc (F.weakenFin i))))
        (f (F.suc (F.fromℕ n)))

-- Bilinearity is proved for the actual polynomial product after the
-- two ordered block substitutions, allowing finite face sums to pass
-- through concatenation without imposing any normal form.
leftLinear : (n m : ℕ) (b : Full.C m .fst)
  → AbGroupHom (Full.A n) (Full.A (n +ℕ m))
leftLinear n m b .fst a = concatenate n m a b
leftLinear n m b .snd = makeIsGroupHom λ a a' →
  cong (_· rightHom n m .fst b) (IsCommRingHom.pres+ (leftHom n m .snd) a a')
  ∙ ·DistL+ (leftHom n m .fst a) (leftHom n m .fst a') (rightHom n m .fst b)
  where open CommRingStr (Full.C (n +ℕ m) .snd)

rightSucLinear : (n m : ℕ) (a : Full.C n .fst)
  → AbGroupHom (Full.A (suc m)) (Full.A (suc (n +ℕ m)))
rightSucLinear n m a .fst b = concatenateRightSuc n m a b
rightSucLinear n m a .snd = makeIsGroupHom λ b b' →
  cong (left₊Hom n m .fst a ·_) (IsCommRingHom.pres+ (right₊Hom n m .snd) b b')
  ∙ ·DistR+ (left₊Hom n m .fst a) (right₊Hom n m .fst b) (right₊Hom n m .fst b')
  where open CommRingStr (Full.C (suc (n +ℕ m)) .snd)

module Leibniz (n m : ℕ) (a : Full.C n .fst) (b : Full.C m .fst) where
  open CommRingStr (Full.C (suc (n +ℕ m)) .snd)
  module Sum = CD.Summation (Full.A (suc (n +ℕ m)))
  module Partition = SumPartition (Full.A (suc (n +ℕ m)))
  module CharTwo = CF.CharacteristicTwo (Full.C (suc (n +ℕ m)))
    (Full.two-zero (suc (n +ℕ m)))

  leftTerms : F.Fin (suc n) → Full.C (suc (n +ℕ m)) .fst
  leftTerms i = concatenate (suc n) m (Full.face n (F.weakenFin i) .fst a) b

  rightTerms : F.Fin (suc m) → Full.C (suc (n +ℕ m)) .fst
  rightTerms j = concatenateRightSuc n m a (Full.face m (F.suc j) .fst b)

  leftPart rightPart cut : Full.C (suc (n +ℕ m)) .fst
  leftPart = Sum.sumFin (suc n) leftTerms
  rightPart = Sum.sumFin (suc m) rightTerms
  cut = concatenate (suc n) m (Full.face n (F.fromℕ (suc n)) .fst a) b

  product-differential : Full.d (n +ℕ m) .fst (concatenate n m a b) ≡ leftPart + rightPart
  product-differential = Partition.sum-partition (suc n) m
    (λ i → Full.face (n +ℕ m) i .fst (concatenate n m a b))
    ∙ cong₂ _+_
      (Sum.sum-cong (suc n)
        (λ i → Full.face (n +ℕ m) (leftFace n m i) .fst (concatenate n m a b))
        leftTerms (λ i → left-face-product n m i a b))
      (Sum.sum-cong (suc m)
        (λ j → Full.face (n +ℕ m) (rightFace n m j) .fst (concatenate n m a b))
        rightTerms (λ j → right-face-product n m j a b))

  left-differential : concatenate (suc n) m (Full.d n .fst a) b ≡ leftPart + cut
  left-differential = CD.HomSummation.preserves-sum (leftLinear (suc n) m b)
      (suc (suc n)) (λ i → Full.face n i .fst a)
    ∙ Partition.sum-last (suc n) (λ i → concatenate (suc n) m (Full.face n i .fst a) b)

  right-differential : concatenateRightSuc n m a (Full.d m .fst b) ≡ cut + rightPart
  right-differential = CD.HomSummation.preserves-sum (rightSucLinear n m a)
      (suc (suc m)) (λ j → Full.face m j .fst b)
    ∙ cong (_+ rightPart) (sym (cut-equality n m a b))

  derivation : Full.d (n +ℕ m) .fst (concatenate n m a b)
    ≡ concatenate (suc n) m (Full.d n .fst a) b
      + concatenateRightSuc n m a (Full.d m .fst b)
  derivation = product-differential
    ∙ sym (CharTwo.cancel-middle-pair leftPart cut rightPart)
    ∙ sym (cong₂ _+_ left-differential right-differential)

-- This is the coaugmented, unnormalized Milnor cobar derivation law in
-- every arity. The right-hand term uses the same canonical ordered
-- target slots as the left-hand term, with no silent arity transport.
concatenation-Leibniz : (n m : ℕ) (a : Full.C n .fst) (b : Full.C m .fst)
  → Full.d (n +ℕ m) .fst (concatenate n m a b)
    ≡ CommRingStr._+_ (Full.C (suc (n +ℕ m)) .snd)
        (concatenate (suc n) m (Full.d n .fst a) b)
        (concatenateRightSuc n m a (Full.d m .fst b))
concatenation-Leibniz = Leibniz.derivation
