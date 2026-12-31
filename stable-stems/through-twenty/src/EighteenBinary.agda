{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenBinary where

-- The involution four times ν* is detected at depth four. The
-- second involution comes from depth ten and so has zero reading
-- there. The sixteen-element bound exhausts the primary component.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInKer)
open import StemThree.FiniteFamilyBound using (Bound)
open import TowerEstimate using (Separated)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer)
open import StemSeven.TorsionTransfer using (Comm)
open import HigherBinary using (module Stem18)
open import DyadicPowers using (module Op)
open import StableTower
open import StableProfiles using (P4)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈; InBracket; module ReadIn)
open import EighteenTail using (d₀)
open import CyclicDyadicPair using (Independent; module Pair)
open import DyadicPowers using (dyadic)
import StableTimeline
import DoubleMarks
import DivisibleKernel
import NuStarDoubles
import NuStarAxis
import NuStarEight
import BinaryCoordinate
import EighteenUpper
open ST using (∣_∣₂)

module Model = Pair 2 0 6 0 refl refl
C = Model.C
e h : fst C
e = Model.A.one , Op.1g Model.B.C
h = Op.1g Model.A.C , Model.B.one
Chart : {G : Group₀} → GroupHom G₁₈ G → fst G → Type
Chart {G} f y = Σ[ v ∈ fst G₁₈ ] InBracket v ×
  (Σ[ q ∈ GroupEquiv C G ] (fst (fst q) e ≡ fst f v) × (fst (fst q) h ≡ y))

abstract
  comm : Comm A
  comm x y = Σ≡Prop (isPropIsInKer (Stem18.A.Test.mul 6))
    (π'-comm 36 {A = S₊∙ 20} (fst x) (fst y))

module For {G : Group₀} (f : GroupHom G₁₈ G) (d : DivisibleKernel.Divides f) (s : Separated f)
  (commutes : Comm G) (small : Bound 16 (fst G))
  (period : (v : fst G) → dyadic G 3 v ≡ Op.1g G) (t : T₁₂) where
  open StableTimeline.Over t using
    (X₂; module B₂; X₃; module B₃; X₄; o₄; module B₄; module D₄; X₅; module B₅; module B₆;
     module B₇; module B₈; module B₉; X₁₀; h₁)
  open EighteenTail.AtQuotient f d s t
  open NuStarDoubles.Over t
  private
    module N = ReadIn.Over f d t using (four; sees)
    module H = DoubleMarks.At 62 {G} using (Mark; step)
    module B = BinaryCoordinate.On 63 P4 41 X₄ o₄ (o₄ (6 , tt)) (D₄.null (6 , tt))
    module F = DivisibleKernel.Compare f₄ L₄.r N.sees using (equal)
    module U = NuStarAxis.Over t using (down; represent)

    late : π' 64 X₁₀ → π' 64 X₅
    late v = fst (B₅.proj 63) (fst (B₆.proj 63) (fst (B₇.proj 63)
      (fst (B₈.proj 63) (fst (B₉.proj 63) v))))

  abstract
    separate : (x : fst G) → H.Mark {X₂} f₂ a₂ 0 x → (v : π' 64 X₁₀) →
      ¬ (dyadic G 2 x ≡ fst f₁₀ v)
    separate x mark v z = T.rec Empty.isProp⊥ (λ { (w , live , d) →
      live (F.equal ∣ w ∣₂ (fst (B₄.proj 63) (late v)) (d ∙ z) ∙ B.next (late v)) })
      (H.step {X₃} {X₄} (B₃.proj 63) f₃ a₃ a₄ step₃ 1 x
        (H.step {X₂} {X₃} (B₂.proj 63) f₂ a₂ a₃ step₂ 0 x mark))

    pair : (x : fst G) → H.Mark {X₂} f₂ a₂ 0 x → (v : π' 64 X₁₀) → ¬ isInKer L₁₀.r v →
      Independent G 2 0 x (fst f₁₀ v)
    pair x mark v nz = period x , twice v , N.four x mark , (λ e → nz (sees v e)) ,
      separate x mark v

    chart : (v : π' 64 X₁₀) → ¬ isInKer L₁₀.r v → T.∥ Chart f (fst f₁₀ v) ∥₁
    chart v live = T.map (λ { (u , nz , m) →
      let x = fst f₂ ∣ u ∣₂
          witness = pair x T.∣ u , nz , refl ∣₁ v live
          module W = Model.With G commutes x (fst f₁₀ v) witness
      in ∣ U.down u ∣₂ , m , W.chart small , W.first , W.second }) U.represent

    both : T.∥ Σ[ y ∈ fst G ] Chart f y ∥₁
    both = T.rec T.squash₁ (λ { (v , live) → T.map (fst f₁₀ ∣ v ∣₂ ,_) (chart ∣ v ∣₂ live) }) hit

module Over = For P.binary d₀ EighteenTail.sep comm EighteenUpper.binary NuStarEight.exponent

abstract
  marked : T.∥ Σ[ y ∈ fst A ] Chart P.binary y ∥₁
  marked = T.rec T.squash₁ Over.both exists₁₂

  classified : T.∥ GroupEquiv C A ∥₁
  classified = T.map (λ z → fst (snd (snd (snd z)))) marked
