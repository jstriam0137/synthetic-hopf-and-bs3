{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircasePointedCellSquare where

-- The vertical comparison is a path of pointed maps on the whole
-- latching pushout. The tail uses the pointed computation for the
-- vertical step, so its basepoint square is carried through recursion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseCellSquare as Cell
import HopfInvariantOne.Geometry.StaircaseCellInclusions as Enter
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Cell.At grid using (module L; module K; module S; module Down; module V; attachment)
  open Enter.At grid using (head-enter; tail-enter; base-enter)

  private
    terminal : (i j : ℕ) → Down.step zero i j ∘∙ L.inclusion zero i j tt
      ≡ V.inclusion zero i j tt ∘∙ attachment zero i j tt
    terminal i j = cong (d ∘∙_) start ∙ ∘∙-idˡ d ∙ finish
      where
      d = Down.step zero i j
      start : L.inclusion zero i j tt ≡ idfun∙ _
      start t = (λ z → base-enter i j z t) , refl
      finish : d ≡ V.inclusion zero i j tt ∘∙ attachment zero i j tt
      finish t = Local.Construction.underlying-step grid i j t , d .snd

    first : (n i j : ℕ) → Down.step (suc n) i j ∘∙ L.inclusion (suc n) i j (left tt)
      ≡ V.inclusion (suc n) i j (left tt) ∘∙ attachment (suc n) i j (left tt)
    first n i j = cong (d ∘∙_) start ∙ finish
      where
      d = Down.step (suc n) i j
      start : L.inclusion (suc n) i j (left tt) ≡ K.join n i j
      start t = (λ z → head-enter n i j z t) , refl
      finish : d ∘∙ K.join n i j ≡ V.inclusion (suc n) i j (left tt) ∘∙ attachment (suc n) i j (left tt)
      finish = (λ t → (λ z → K.completed n i j z t) , base t)
        where
        apex = pt (Stair.Construction.Stair grid (suc n) i j)
        base : PathP (λ t → K.completed n i j (pt (L.L (suc n) i j (left tt))) t ≡ apex)
          ((d ∘∙ K.join n i j) .snd) (d .snd)
        base = subst (λ p → PathP (λ t → p t ≡ apex) ((d ∘∙ K.join n i j) .snd) (d .snd))
          (rUnit refl) (sym (lUnit (d .snd)))

    tail : (n i j : ℕ) (k : Slot n) → L.inclusion (suc n) i j (right k)
      ≡ S.tail (suc n) i j ∘∙ L.inclusion n (suc i) j k
    tail n i j k t = (λ z → tail-enter n i j k z t) , L.inclusion (suc n) i j (right k) .snd

  square : (n i j : ℕ) (k : Slot n) → Down.step n i j ∘∙ L.inclusion n i j k
    ≡ V.inclusion n i j k ∘∙ attachment n i j k
  square zero i j tt = terminal i j
  square (suc n) i j (left tt) = first n i j
  square (suc n) i j (right k) =
    cong (d ∘∙_) (tail n i j k)
    ∙ sym (∘∙-assoc d (S.tail (suc n) i j) l)
    ∙ cong (_∘∙ l) (Down.step-tail n i j)
    ∙ ∘∙-assoc t (Down.step n (suc i) j) l
    ∙ cong (t ∘∙_) (square n (suc i) j k)
    ∙ sym (∘∙-assoc t (V.inclusion n (suc i) j k) (attachment n (suc i) j k))
    where
    d = Down.step (suc n) i j
    l = L.inclusion n (suc i) j k
    t = S.tail n i j
