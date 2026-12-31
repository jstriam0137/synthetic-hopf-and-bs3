{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenLongClass where

-- Read a length-five string of Sq¹ entries in a quotient. Its
-- last observation cannot be lost in a divisible kernel, even
-- though the next degree at filtration seven is not empty.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import BinaryTowerLES using (V; module Op)
open import DyadicPowers using (dyadic)
open import TowerEstimate using (Separated)
open import DivisibleKernel using (Divides; module Along; module Compare)
open import StableProfiles
open import StableTower
import AdamsDoubleReadout as Read
import StableTimeline
import DoubleMarks
import BinaryCoordinate
import FifteenDoubles
open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t
  open FifteenDoubles.Over t
  private
    module A = Read.At 59 using (Hit)
    module N = BinaryCoordinate.Positive 59 P8 37 X₈ o₈ (o₈ (1 , tt)) (D₈.null (1 , tt)) using (double)
    module E = BinaryCoordinate.Positive 59 P5 40 X₅ o₅ (o₅ (5 , tt)) (D₅.null (5 , tt))
      using (double; next)

  module ReadIn {G : Group₀} (f₀ : GroupHom (V 60 X₀) G) (d₀ : Divides f₀)
    (separated : Separated f₀) (m₂ : isInjective (B₂.proj 60)) (m₆ : isInjective (B₆.proj 60)) where
    module H = DoubleMarks.At 59 {G} using (Mark; begin; step)
    module R = C₅.Axis (5 , tt) using (r)
    f₁ = compGroupHom (B₀.proj 60) f₀
    f₂ = compGroupHom (B₁.proj 60) f₁
    f₃ = compGroupHom (B₂.proj 60) f₂
    f₄ = compGroupHom (B₃.proj 60) f₃
    f₅ = compGroupHom (B₄.proj 60) f₄
    f₆ = compGroupHom (B₅.proj 60) f₅
    f₇ = compGroupHom (B₆.proj 60) f₆
    f₈ = compGroupHom (B₇.proj 60) f₇
    f₉ = compGroupHom (B₈.proj 60) f₈

    private
      abstract
        d₁ : Divides f₁
        d₁ = Along.ascend (B₀.proj 60) f₀ d₀ (D₀.doubled 59) (D₀.vacant 60 tt)
      abstract
        d₂ : Divides f₂
        d₂ = Along.ascend (B₁.proj 60) f₁ d₁ (D₁.doubled 59) (D₁.vacant 60 tt)
      abstract
        d₃ : Divides f₃
        d₃ = Along.ascend (B₂.proj 60) f₂ d₂ (D₂.doubled 59) m₂
      abstract
        d₄ : Divides f₄
        d₄ = Along.ascend (B₃.proj 60) f₃ d₃ (D₃.doubled 59) (D₃.vacant 60 tt)
      abstract
        d₅ : Divides f₅
        d₅ = Along.ascend (B₄.proj 60) f₄ d₄ (D₄.doubled 59) (D₄.vacant 60 tt)
      abstract
        d₆ : Divides f₆
        d₆ = Along.ascend (B₅.proj 60) f₅ d₅ (D₅.doubled 59) (D₅.vacant 60 tt)
      abstract
        d₇ : Divides f₇
        d₇ = Along.ascend (B₆.proj 60) f₆ d₆ (D₆.doubled 59) m₆

      down₉ = compGroupHom (B₈.proj 60) (compGroupHom (B₇.proj 60)
        (compGroupHom (B₆.proj 60) (compGroupHom (B₅.proj 60)
        (compGroupHom (B₄.proj 60) (compGroupHom (B₃.proj 60)
        (compGroupHom (B₂.proj 60) (compGroupHom (B₁.proj 60) (B₀.proj 60))))))))

    abstract
      sees₈ : (x : π' 61 X₈) → isInKer f₈ x → isInKer L₈.r x
      sees₈ = Along.invisible (B₇.proj 60) f₇ d₇ (D₇.doubled 59) L₈.r invisible₈ N.double

      sees₅ : (x : π' 61 X₅) → isInKer f₅ x → isInKer R.r x
      sees₅ = Along.invisible (B₄.proj 60) f₄ d₄ (D₄.doubled 59) R.r
        (λ x h → cong (fst R.r) (D₄.vacant 60 tt x h)
          ∙ Cubical.Algebra.Group.Morphisms.IsGroupHom.pres1 (snd R.r)) E.double

      stops : (x : π' 61 X₈) → Op.twice G (fst f₈ x) ≡ Op.1g G
      stops = DoubleMarks.Last.ends (B₈.proj 60) f₈ (D₈.doubled 59) (separated down₉ v₉)

    Marked = H.Mark {X₈} f₈ a₈ 4

    abstract
      long : A.Hit X₄ a₄ → T.∥ Σ[ x ∈ fst G ] Marked x ∥₁
      long h = T.map (λ { (x , m) → x ,
        H.step {X₇} {X₈} (B₇.proj 60) f₇ a₇ a₈ step₇ 3 x
          (H.step {X₆} {X₇} (B₆.proj 60) f₆ a₆ a₇ step₆ 2 x
          (H.step {X₅} {X₆} (B₅.proj 60) f₅ a₅ a₆ step₅ 1 x
          (H.step {X₄} {X₅} (B₄.proj 60) f₄ a₄ a₅ step₄ 0 x m))) }) (H.begin {X₄} f₄ a₄ h)

      order : (x : fst G) → Marked x → dyadic G 5 x ≡ Op.1g G
      order x = T.rec (Op.is-set G _ _) λ { (u , _ , e) →
        cong (Op.twice G) (sym e) ∙ stops ∣ u ∣₂ }

      live : (x : fst G) → Marked x → ¬ (dyadic G 4 x ≡ Op.1g G)
      live x m h = T.rec Empty.isProp⊥ (λ { (u , nz , e) → nz (sees₈ ∣ u ∣₂ (e ∙ h)) }) m

      different : (x : fst G) → Marked x → (v : π' 61 X₅) → ¬ isInKer R.r v →
        ¬ (dyadic G 4 x ≡ fst f₅ v)
      different x m v nz h = T.rec Empty.isProp⊥ (λ { (u , _ , e) →
        let y = fst (B₆.proj 60) (fst (B₇.proj 60) ∣ u ∣₂)
        in nz (Compare.equal f₅ R.r sees₅ v (fst (B₅.proj 60) y) (sym (e ∙ h)) ∙ E.next y) }) m
