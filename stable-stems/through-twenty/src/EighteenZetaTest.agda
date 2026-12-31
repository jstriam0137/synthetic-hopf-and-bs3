{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenZetaTest where

-- Raise the primitive ζ bracket on S⁹. From S¹¹ on the
-- suspensions are equivalences, so the 252-test is preserved.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import SuspendedClasses using (normalize)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (η; η²)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SixteenSixExact using (Y)
open import ElevenHighKernel using (A₉)
open import ElevenStability using (eleven)
open import FourteenSixComplete using (primitive-value)
open import ZetaBracketParity using (a; b; c; module Low; module High; up; odd)
import TodaPairRaise
import TodaSuspension
import HigherStems.Toda as Toda
open IsGroupHom
open ST using (∣_∣₂)

D₁₇ = π'Gr 27 (S₊∙ 17)
module Before = Toda.Bracket (degree 16 2) (η 14) (η² 14 ∘∙ σ 11)
D = π'Gr 28 (S₊∙ 18)
module Top = Toda.Bracket (degree 17 2) (η 15) (η² 15 ∘∙ σ 12)

private
  module A = GroupStr (snd D)
  j₁₇ = compGroupEquiv eleven (Stem.stabilize 11 4)
  f₁₇ = fst (fst j₁₇)
  j = compGroupEquiv eleven (Stem.stabilize 11 5)
  f = fst (fst j)
  p = Torsion.scale D (π'-comm 27 {A = S₊∙ 18}) 252
  abstract
    lift : (x : fst A₉) → Low.Member x → High.Member (fst up x)
    lift = TodaPairRaise.Twice.send (degree 8 2) (η 6) a (degree 9 2) (η 7) b (degree 10 2) (η 8) c
      (ordinary-degree-class 8 2) (cong ∣_∣₂ (normalize 9 (η 6))) (cong ∣_∣₂ (normalize 18 a))
      (ordinary-degree-class 9 2) (cong ∣_∣₂ (normalize 10 (η 7))) (cong ∣_∣₂ (normalize 19 b))

    first : c ≡ η² 8 ∘∙ σ 5
    first = cong (suspMap 19) (suspend-composite-at 11 18 (η² 6) (σ 3))
      ∙ suspend-composite-at 12 19 (η² 7) (σ 4)

    step11 : (x : fst (π'Gr 21 (S₊∙ 11))) → Toda.Bracket.Member (degree 10 2) (η 8) c x →
      Toda.Bracket.Member (degree 12 2) (η 10) (η² 10 ∘∙ σ 7) (fst (iterate 21 10 2) x)
    step11 = TodaPairRaise.Twice.send (degree 10 2) (η 8) c
      (degree 11 2) (η 9) (η² 9 ∘∙ σ 6) (degree 12 2) (η 10) (η² 10 ∘∙ σ 7)
      (ordinary-degree-class 10 2) (cong ∣_∣₂ (normalize 11 (η 8)))
      (cong ∣_∣₂ (normalize 20 c ∙ cong (suspMap 20) first
        ∙ suspend-composite-at 13 20 (η² 8) (σ 5)))
      (ordinary-degree-class 11 2) (cong ∣_∣₂ (normalize 12 (η 9)))
      (cong ∣_∣₂ (normalize 21 (η² 9 ∘∙ σ 6)
        ∙ suspend-composite-at 14 21 (η² 9) (σ 6)))

    step13 : (x : fst (π'Gr 23 (S₊∙ 13))) → Toda.Bracket.Member (degree 12 2) (η 10) (η² 10 ∘∙ σ 7) x →
      Toda.Bracket.Member (degree 14 2) (η 12) (η² 12 ∘∙ σ 9) (fst (iterate 23 12 2) x)
    step13 = TodaPairRaise.Twice.send (degree 12 2) (η 10) (η² 10 ∘∙ σ 7)
      (degree 13 2) (η 11) (η² 11 ∘∙ σ 8) (degree 14 2) (η 12) (η² 12 ∘∙ σ 9)
      (ordinary-degree-class 12 2) (cong ∣_∣₂ (normalize 13 (η 10)))
      (cong ∣_∣₂ (normalize 22 (η² 10 ∘∙ σ 7)
        ∙ suspend-composite-at 15 22 (η² 10) (σ 7)))
      (ordinary-degree-class 13 2) (cong ∣_∣₂ (normalize 14 (η 11)))
      (cong ∣_∣₂ (normalize 23 (η² 11 ∘∙ σ 8)
        ∙ suspend-composite-at 16 23 (η² 11) (σ 8)))

    step15 : (x : fst (π'Gr 25 (S₊∙ 15))) → Toda.Bracket.Member (degree 14 2) (η 12) (η² 12 ∘∙ σ 9) x →
      Toda.Bracket.Member (degree 16 2) (η 14) (η² 14 ∘∙ σ 11) (fst (iterate 25 14 2) x)
    step15 = TodaPairRaise.Twice.send (degree 14 2) (η 12) (η² 12 ∘∙ σ 9)
      (degree 15 2) (η 13) (η² 13 ∘∙ σ 10) (degree 16 2) (η 14) (η² 14 ∘∙ σ 11)
      (ordinary-degree-class 14 2) (cong ∣_∣₂ (normalize 15 (η 12)))
      (cong ∣_∣₂ (normalize 24 (η² 12 ∘∙ σ 9)
        ∙ suspend-composite-at 17 24 (η² 12) (σ 9)))
      (ordinary-degree-class 15 2) (cong ∣_∣₂ (normalize 16 (η 13)))
      (cong ∣_∣₂ (normalize 25 (η² 13 ∘∙ σ 10)
        ∙ suspend-composite-at 18 25 (η² 13) (σ 10)))

    above : (x : fst Y) → High.Member x → Before.Member (f₁₇ x)
    above x m = step15 _ (step13 _ (step11 x m))

    survives₁₇ : (x : fst Y) → ¬ Period 252 Y x → ¬ Period 252 D₁₇ (f₁₇ x)
    survives₁₇ x nz t = nz (cong (pos 252 ℤ[ Y ]·_) (sym (retEq (fst j₁₇) x))
      ∙ send {n = 252} (GroupEquiv→GroupHom (invGroupEquiv j₁₇)) (f₁₇ x) t)

    last : (x : fst Y) → High.Member x → Top.Member (A.inv (f x))
    last x m = TodaSuspension.Between.member-at (degree 16 2) (η 14) (η² 14 ∘∙ σ 11)
      (degree 17 2) (η 15) (η² 15 ∘∙ σ 12)
      (ordinary-degree-class 16 2) (cong ∣_∣₂ (normalize 17 (η 14)))
      (cong ∣_∣₂ (normalize 26 (η² 14 ∘∙ σ 11)
        ∙ suspend-composite-at 19 26 (η² 14) (σ 11)))
      _ (above x m)

    survives : (x : fst Y) → ¬ Period 252 Y x → ¬ Period 252 D (A.inv (f x))
    survives x nz t = nz (cong (pos 252 ℤ[ Y ]·_) (sym (retEq (fst j) x))
      ∙ send {n = 252} (GroupEquiv→GroupHom (invGroupEquiv j)) (f x)
        (cong (fst p) (sym (GroupTheory.invInv D _)) ∙ presinv (snd p) (A.inv (f x))
          ∙ cong A.inv t ∙ GroupTheory.inv1g D))

abstract
  exists₁₇ : T.∥ Σ[ t ∈ fst D₁₇ ] Before.Member t × (¬ Period 252 D₁₇ t) ∥₁
  exists₁₇ = T.map (λ { (x , m , _) → let y = fst up x in let q = lift x m in
    f₁₇ y , above y q , survives₁₇ y (odd y q) }) primitive-value

  exists : T.∥ Σ[ t ∈ fst D ] Top.Member t × (¬ Period 252 D t) ∥₁
  exists = T.map (λ { (x , m , _) → let y = fst up x in let q = lift x m in
    A.inv (f y) , last y q , survives y (odd y q) }) primitive-value
