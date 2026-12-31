{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenEstimate where

-- The two doubled lifts of κν in stem 17 give nonzero boundaries
-- out of stem 18. They cut the four labels at stage 4 down to two
-- and eliminate the single possible factor at stage 5.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.FiniteFamilyBound using (ImageBound)

private module BoundaryImageCost where
  -- For A → C → D → B exact at D, failure of injectivity at D
  -- costs a factor of two in the number of labels for the image
  -- in C. No choice of a nonzero class of D is necessary.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; zero-≤; suc-≤-suc; ≤-·-cancelʳ; ≤-·ˡ)
  open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
  open import Cubical.Data.Fin.Properties using (Fin-fst-≡; isPropFin1)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isInjective)
  open import BinarySeparation using (Coordinates)
  open IsGroupHom

  module At {A C D B : Group₀} (q : GroupHom A C) (δ : GroupHom C D) (p : GroupHom D B)
    (zero-map : (x : fst A) → isInKer δ (fst q x))
    (exact : (x : fst D) → isInKer p x → isInIm δ x) where
    private
      module V = GroupStr (snd D)
      pair : (a : fst C) → Fin 2 → fst C
      pair a (0 , _) = GroupStr.1g (snd C)
      pair a (1 , _) = a
      pair a (suc (suc _) , ())

      abstract
        trivial : ImageBound 1 (fst δ) → isInjective p
        trivial small x h = T.rec (V.is-set _ _) (λ { (v , e) → T.rec (V.is-set _ _)
          (λ { (label , ctrl) → sym e ∙ ctrl fone fzero (isPropFin1 _ _) ∙ pres1 (snd δ) })
          (small 2 (pair v)) }) (exact x h)

      cost : ¬ isInjective p → (v : ℕ) → ImageBound v (fst δ) → 2 ≤ v
      cost fail zero h = T.rec (Cubical.Data.Nat.Order.isProp≤) (λ { (label , _) →
        Empty.rec (snd (label fzero)) }) (h 2 (pair (GroupStr.1g (snd C))))
      cost fail (suc zero) h = Empty.rec (fail (trivial h))
      cost fail (suc (suc v)) _ = suc-≤-suc (suc-≤-suc zero-≤)

    halve : (n : ℕ) → Coordinates (n · 2) C → ¬ isInjective p → ImageBound n (fst q)
    halve n capacity fail l f =
      let r , v , total , (label , control) , image =
            capacity δ (λ i → fst q (f i)) (λ i → zero-map (f i))
          size : r ≤ n
          size = ≤-·-cancelʳ {m = r} {k = 1} {n = n}
            (subst (r · 2 ≤_) total (≤-·ˡ {k = r} (cost fail v image)))
          include : Fin r → Fin n
          include = λ i → fst i , <→<ᵗ (≤-trans (<ᵗ→< (snd i)) size)
      in T.∣ (λ i → include (label i)) , (λ i j e → control i j (Fin-fst-≡ (cong fst e))) ∣₁

import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.GroupImageBound using (extension-from-lift)
open import BinaryTowerLES using (V)
open import TowerEstimate using (Tower; step; end; Separated)
open import StableProfiles
open import StableTower
import StableTimeline
import StableDivision
import TowerPrimary
import LayerOrder
import InvisibleAxis as Axis
import SixteenKernel

open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (X₀; o₀; o₁; o₂; o₃; o₄; o₅;
     module B₀; module B₁; module B₂; module B₃; module B₄; module B₅;
     module C₀; module C₁; module D₄; module D₅)
  open SixteenKernel.Over t using (Source)
  open SixteenKernel.Over.D t using (invisible₆; step₅)
  private
    prefix : Tower X₀
    prefix = step P0 45 o₀ (step P1 44 o₁ (step P2 43 o₂
      (step P3 42 o₃ (step P4 41 o₄ (step P5 40 o₅ end)))))

  abstract
    fails₄ : Source → ¬ isInjective (B₄.proj 62)
    fails₄ s mono = T.rec Empty.isProp⊥ (λ { (v , nz , e) → T.rec Empty.isProp⊥
      (λ { (w , hit , p) → hit (invisible₆ ∣ w ∣₂ (p ∙ mono _ e)) })
      (step₅ v nz) }) s

    fourth : Source → ImageBound 2 (fst (B₄.F.A→B 63))
    fourth s = BoundaryImageCost.At.halve (D₄.F.A→B 63) (D₄.F.B→fib 62) (B₄.proj 62)
      (λ x → D₄.F.Im-A→B⊂Ker-B→fib 62 _ T.∣ x , refl ∣₁)
      (D₄.F.Ker-fib→A⊂Im-B→fib 62) 2 (LayerOrder.At.bound P4 41 63) (fails₄ s)

    fifth : Source → ImageBound 1 (fst (B₅.F.A→B 63))
    fifth s = BoundaryImageCost.At.halve (D₅.F.A→B 63) (D₅.F.B→fib 62) (B₅.proj 62)
      (λ x → D₅.F.Im-A→B⊂Ker-B→fib 62 _ T.∣ x , refl ∣₁)
      (D₅.F.Ker-fib→A⊂Im-B→fib 62) 1 (LayerOrder.At.bound P5 40 63) (SixteenKernel.Over.fails t s)

  module In {G : Group₀} (f₀ : GroupHom (V 63 X₀) G) (sep : Separated f₀) where
    f₁ = compGroupHom (B₀.proj 63) f₀
    f₂ = compGroupHom (B₁.proj 63) f₁
    f₃ = compGroupHom (B₂.proj 63) f₂
    f₄ = compGroupHom (B₃.proj 63) f₃
    f₅ = compGroupHom (B₄.proj 63) f₄
    f₆ = compGroupHom (B₅.proj 63) f₅

    abstract
      tail : ImageBound 2 (fst f₆)
      tail = TowerPrimary.count-at (StableTimeline.Suffix.tower₆ t) 61 (StableDivision.positive t 17 (2 , refl)) f₆
        (λ j → sep (compGroupHom j (TowerPrimary.down prefix 63)))

      middle : Source → ImageBound 4 (fst f₄)
      middle s = extension-from-lift f₄ (B₄.F.A→B 63) {m = 2} {n = 2}
        (fst (B₄.proj 63)) (fourth s) (B₄.F.Ker-A→B⊂Im-fib→A 63)
        (extension-from-lift f₅ (B₅.F.A→B 63) {m = 1} {n = 2}
          (fst (B₅.proj 63)) (fifth s) (B₅.F.Ker-A→B⊂Im-fib→A 63) tail)

      early : Source → ImageBound 8 (fst f₃)
      early s = extension-from-lift f₃ (B₃.F.A→B 63) {m = 2} {n = 4}
        (fst (B₃.proj 63)) (λ l u → TowerPrimary.capacity (LayerOrder.At.bound P3 42 63) l
          (λ i → fst (B₃.F.A→B 63) (u i))) (B₃.F.Ker-A→B⊂Im-fib→A 63) (middle s)

      bound : Source → ImageBound 16 (fst f₀)
      bound s = Axis.At.descend (B₀.proj 63) f₀ (C₀.all 63 tt)
        (Axis.At.descend (B₁.proj 63) f₁ (C₁.all 63 tt)
          (extension-from-lift f₂ (B₂.F.A→B 63) {m = 2} {n = 8}
            (fst (B₂.proj 63)) (λ l u → TowerPrimary.capacity (LayerOrder.At.bound P2 43 63) l
              (λ i → fst (B₂.F.A→B 63) (u i))) (B₂.F.Ker-A→B⊂Im-fib→A 63) (early s)))
