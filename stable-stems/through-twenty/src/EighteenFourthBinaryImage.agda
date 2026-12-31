{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFourthBinaryImage where

-- The quadratic Hopf image in dimension sixteen is the unique
-- involution in the seventh stem. After right multiplication by σ
-- it becomes the nonzero midpoint of the marked C₁₆ axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Nat using (zero; suc; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; isInjective→isMono; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StablePrecomposition using (module StableRight)
open import StemSeven.Projection using (G)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import HopfLiftDesuspension using (suspend-composite-at)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period)
open import OddSphereFiniteness using (module Odd)
open import FiveFibre using (James; Agreement)
open import FourteenthDescent using (A₉; E₈)
open import FourteenOctonionKernel using (σ²₉; top)
open import FourteenSevenEleven using (marked-nine)
open import EighteenSixExact using (A₅; c₅)
open import FiniteKernelLift using (Family)
open import KernelLabels using (Reach)
open import BinaryBounds using (Upper; Image; module Along)
import CyclicPrimaryLine
import ElevenJamesImage as J
import FourteenthOctonion
import BS3OctonionicProjection
import BinaryReach
import LoopHopf
import FiveFibre
open IsGroupHom
open S using (∣_∣₂)

module L = LoopHopf.Between (S₊∙ 4) (S₊∙ 8)
A₄ = π'Gr 21 (S₊∙ 4)
c₄ = π'-comm 20 {A = S₊∙ 4}
E₄ = suspMapπ'Hom {A = S₊∙ 4} 21
H : James → GroupHom A₅ A₉
H h = L.H h 21
private
  module A = GroupStr (snd A₉)
  module B = CyclicPrimaryLine.With 0 119 239 (seventh-stem 0) refl
  module F = Chart 15 (C 16) idGroupEquiv
  module V = Chart 239 G (seventh-stem 0)
  right = StableRight.precompose 7 7 (σ 7) (S₊∙ 9)
  point = fst right J.b

  abstract
    value : J.b ≡ pos 120 ℤ[ G ]· ∣ σ 0 ∣₂
    value = let i , t = B.cover J.b J.b-two in sym t ∙ choose i t
      ∙ cong (pos 120 ℤ[ G ]·_) (seventh-stem-at-one 0)
      where
      choose : (i : Fin 2) → fst B.line i ≡ J.b → fst B.line i ≡ B.g
      choose (zero , tt) t = Empty.rec (J.b-live (sym t ∙ pres1 (snd B.line)))
      choose (suc zero , tt) t = GroupStr.·IdR (snd G) B.g

    square : fst right ∣ σ 0 ∣₂ ≡ σ²₉
    square = sym (cong (fst E₈) (cong (fst FourteenthOctonion.post) top)
      ∙ cong ∣_∣₂ (suspend-composite-at 14 21 BS3OctonionicProjection.projection (σ 6)))

    period₂ : Period 2 A₉ point
    period₂ = send {n = 2} right J.b J.b-two

    live : ¬ (point ≡ 1π' 23)
    live z = T.rec Empty.isProp⊥ (λ { (e , m) → test e m }) marked-nine
      where
      test : (e : GroupEquiv (C 16 ⊕ C 4) A₉) →
        fst (fst e) (fone , fzero) ≡ σ²₉ → Empty.⊥
      test e m = snotz (F.detect 120 (mono _ y))
        where
        j : GroupHom (C 16) (C 16 ⊕ C 4)
        j = (λ i → i , fzero) , makeIsGroupHom (λ _ _ → refl)
        g : GroupHom (C 16) A₉
        g = compGroupHom j (GroupEquiv→GroupHom e)
        y : isInKer g (pos 120 ℤ[ C 16 ]· F.generator)
        y = homPresℤ· g F.generator (pos 120) ∙ cong (pos 120 ℤ[ A₉ ]·_) (m ∙ sym square)
          ∙ sym (homPresℤ· right ∣ σ 0 ∣₂ (pos 120)) ∙ cong (fst right) (sym value) ∙ z
        mono : isInjective g
        mono i t = cong fst (sym (retEq (fst e) (fst j i))
          ∙ cong (invEq (fst e)) (t ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _)

  line = Generated.hom A₉ point 1 period₂
  abstract
    injective : isInjective line
    injective (zero , tt) t = refl
    injective (suc zero , tt) t = Empty.rec (live (sym (A.·IdR point) ∙ t))

family : Family 2 (fst A₉)
family = fst line , isInjective→isMono line injective

module On (h : James) (p : Agreement h) where
  module X = L.With h (FiveFibre.On.j h p) (λ _ → refl) 21

  abstract
    hit : (i : Fin 2) → isInIm (H h) (fst line i)
    hit (zero , tt) = T.∣ 1π' 23 , pres1 (snd (H h)) ∙ sym (pres1 (snd line)) ∣₁
    hit (suc zero , tt) = T.map (λ { (v , t , q) → S.map (_∘∙ σ 7) v ,
      L.Right.natural 21 14 (σ 6) h v ∙ cong (fst right) q ∙ sym (A.·IdR point) }) (J.sample h p)

    reach : (i : Fin 2) → Reach (H h) (fst family i)
    reach i = BinaryReach.lift c₅ (H h) 1 _ (send {n = 2} line i (period 1 1 i)) (hit i)
      (Odd.bounded 1 17)

    image : Upper {A₅} 32 c₅ → Image 16 c₄ E₄
    image small = Along.factor c₄ c₅ E₄ (H h) X.annihilate 1 16 small family reach
