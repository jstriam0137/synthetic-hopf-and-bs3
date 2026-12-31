{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenThirdBinary where

-- The remaining 2-primary extension on S³ is nonsplit on
-- precisely one axis. A Moore half accounts for the order-four
-- generator. The bracket giving ρⁱᵛ lifts with order two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import SuspendedEtaChain using (η₃; η₄)
open import HopfLiftDesuspension using (suspend-composite-at)
open import ThreeByThree using (Period)
open import PrimeTransfer using (Reduced)
open import ThirteenLow using (module Hopf)
open import JamesTest using (James; Agreement)
open import FifteenFifthInclusion using (x; a; E²)
open import FifteenFifthBracket using (Witness)
open import SixteenLowCharts using (module Axes)
open import SeventeenJamesKernel using (c; axes; post)
open import SeventeenSuspension using (G)
open import SplitKernel using (e₁; e₂)
open import KleinByKlein using (Model)
import SeventeenJamesKernel as Kernel
import SeventeenSecondLift as Second
import MooreJamesThird as First
import FifteenThirdBinary as Previous
import FifteenFifthBinary as Axis
import FifteenFifthMarked as Mark
import KleinByKlein
import ReflectingJamesReadout as James
open S using (∣_∣₂)

module Bit = Torsion G c 4
private
  f = suspMapπ'Hom {A = S₊∙ 2} 17
  q = π'∘∙Hom 19 (η₃ ∘∙ η₄)
  abstract
    read : (v : π' 18 (S₊∙ 3)) → fst post (fst f (fst (Hopf.post 15) v)) ≡ fst q (fst E² v)
    read = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂
      (suspend-composite-at 2 18 HopfMap (suspMap 17 (HopfMap ∘∙ g))
        ∙ cong (η₃ ∘∙_) (cong (suspMap 18) (suspend-composite-at 2 17 HopfMap g)
          ∙ suspend-composite-at 3 18 η₃ (suspMap 17 g))
        ∙ sym (∘∙-assoc η₃ η₄ (suspMap 18 (suspMap 17 g))))

    value : fst q a ≡ fst axes e₁
    value = sym (cong (fst post) Axes.first ∙ read x)

module On (h : James) (p : Agreement h) where
  private module A = Kernel.On h p
  module M = First.On.Degree h p 17
  module U = KleinByKlein.On c Axis.c A.H axes A.mono A.killed A.covers Axis.reduced Mark.binary

  module Basis (w : Witness) (y z : fst G) (r : fst A.H y ≡ a) (s : fst A.H z ≡ fst w)
      (t : pos 2 ℤ[ G ]· y ≡ fst q a) (u : Period 2 G z) where
    module Chart = U.With y z
      (r ∙ sym Mark.first ∙ Mark.Whole.first e₁)
      (s ∙ sym (Mark.unique (fst w) (Axis.At.marked w)) ∙ sym Mark.second ∙ Mark.Whole.first e₂)
      (t ∙ value) u

  abstract
    chart : T.∥ GroupEquiv Model Bit.group ∥₁
    chart = T.rec2 T.squash₁ (λ { (v , t , r) (w , z , s , u) →
      T.∣ Basis.Chart.chart w v z t s r u ∣₁ })
      (M.exists x (snd (fst (fst Previous.chart) fone))) (Second.At.hit h p)

abstract
  reduced : Reduced 4 G
  reduced v t = T.rec (S.squash₂ _ _) (λ p → On.U.reduced James.james p v t) James.comparison

  chart : T.∥ GroupEquiv Model Bit.group ∥₁
  chart = T.rec T.squash₁ (On.chart James.james) James.comparison
