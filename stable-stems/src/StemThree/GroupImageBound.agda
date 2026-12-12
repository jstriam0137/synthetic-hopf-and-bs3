{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.GroupImageBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin; fzero; any?)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; Ker; IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound

private
  module Representatives {l m : ℕ} (label : Fin (suc l) → Fin m) where
    index : Fin m → Fin (suc l)
    index a with any? (λ i → discreteFin (label i) a)
    ... | yes (i , p) = i
    ... | no _ = fzero

    occupied : (i : Fin (suc l)) → label (index (label i)) ≡ label i
    occupied i with any? (λ j → discreteFin (label j) (label i))
    ... | yes (j , p) = p
    ... | no absent = Empty.rec (absent (i , refl))

  difference : {G H : Group₀} (h : GroupHom G H) (x y : fst G) →
    fst h (GroupStr._·_ (snd G) x (GroupStr.inv (snd G) y)) ≡
    GroupStr._·_ (snd H) (fst h x) (GroupStr.inv (snd H) (fst h y))
  difference {H = H} h x y = IsGroupHom.pres· (snd h) x _
    ∙ cong (GroupStr._·_ (snd H) (fst h x)) (IsGroupHom.presinv (snd h) y)

module _ {G H Q : Group₀} (h : GroupHom G H) (q : GroupHom G Q) where
  private
    module GG = GroupStr (snd G)
    module HH = GroupStr (snd H)
    module QQ = GroupStr (snd Q)
    module HT = GroupTheory H

  kernel-read : Ker q → fst H
  kernel-read = fst h ∘ fst

  -- A first label controls q. A second controls the readout of the difference
  -- from the reference element of that first label.
  extension : {m n : ℕ} → ImageBound m (fst q) →
    ImageBound n kernel-read → ImageBound (m · n) (fst h)
  extension bound-q bound-kernel zero f = PT.∣ (λ ()) , (λ ()) ∣₁
  extension {m} {n} bound-q bound-kernel (suc l) f =
    PT.rec PT.squash₁ choose (bound-q (suc l) f)
    where
    choose : Labels m (fst q ∘ f) → PT.∥ Labels (m · n) (fst h ∘ f) ∥₁
    choose (label , control) = PT.map combine (bound-kernel (suc l) normalized)
      where
      module R = Representatives label
      reference : Fin (suc l) → Fin (suc l)
      reference i = R.index (label i)

      normalized : Fin (suc l) → Ker q
      normalized i = (f i GG.· GG.inv (f (reference i))) ,
        (difference q (f i) (f (reference i))
        ∙ cong (λ z → fst q (f i) QQ.· QQ.inv z)
          (control (reference i) i (R.occupied i)) ∙ QQ.·InvR (fst q (f i)))

      combine : Labels n (kernel-read ∘ normalized) → Labels (m · n) (fst h ∘ f)
      combine (second , second-control) = (λ i → pair-label (label i , second i)) , agree
        where
        agree : (i j : Fin (suc l)) → pair-label (label i , second i) ≡
          pair-label (label j , second j) → fst h (f i) ≡ fst h (f j)
        agree i j same = HT.·CancelR (HH.inv (fst h (f (reference i))))
          (sym (difference h (f i) (f (reference i)))
          ∙ second-control i j (cong snd both)
          ∙ difference h (f j) (f (reference j))
          ∙ cong (λ a → fst h (f j) HH.· HH.inv (fst h (f (R.index a)))) (sym (cong fst both)))
          where
          both = pair-label-injective same

  -- Exactness may supply merely chosen preimages in any source type.
  kernel-bound : {K : Type₀} {n : ℕ} (r : K → fst G) →
    ((g : fst G) → fst q g ≡ QQ.1g → PT.∥ Σ[ k ∈ K ] r k ≡ g ∥₁) →
    ImageBound n (fst h ∘ r) → ImageBound n kernel-read
  kernel-bound r exact = image-via kernel-read (fst h ∘ r)
    (λ { (g , null) → PT.map (λ { (k , p) → k , cong (fst h) p }) (exact g null) })

  extension-from-lift : {K : Type₀} {m n : ℕ} (r : K → fst G) →
    ImageBound m (fst q) →
    ((g : fst G) → fst q g ≡ QQ.1g → PT.∥ Σ[ k ∈ K ] r k ≡ g ∥₁) →
    ImageBound n (fst h ∘ r) → ImageBound (m · n) (fst h)
  extension-from-lift r bound-q exact bound-source =
    extension bound-q (kernel-bound r exact bound-source)
