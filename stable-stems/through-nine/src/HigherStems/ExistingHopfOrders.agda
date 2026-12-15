{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.ExistingHopfOrders where

-- Reuse the proved low-stem order bounds. Keep this large dependency
-- separate from the elementary Toda and composition constructions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; isEquiv; idIsEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (ptSn)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Stable using (K; bridge; comparison-path; stabilize)
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import StemThree.QuaternionicUpperBound as ThirdBound
import BS3OctonionicProjection as Octonion
import StemSeven.PrimaryAssembly as Assembly
import HigherStems.HopfPrimary as Hopf

private
  module Seven = Assembly.FromProjection Octonion.projection Octonion.spherical
  module Three = ThirdBound.Construction (ptSn 3) Stage.sphere3-multiply
    (subst isEquiv (sym (funExt Stage.sphere3-unit-left)) (idIsEquiv _))
    (subst isEquiv (sym (funExt Stage.sphere3-unit-right)) (idIsEquiv _))

abstract
  third-period : pos 24 ℤ[ Hopf.Three.G 0 ]· ST.∣ Hopf.ν 0 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Three.G 0))
  third-period = Three.twenty-four-suspension-zero

  seventh-period : pos 240 ℤ[ Hopf.Seven.G 0 ]· ST.∣ Hopf.σ 0 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Seven.G 0))
  seventh-period = sym (retEq (fst bridge) _)
    ∙ cong (invEq (fst bridge))
      (homPresℤ· (GroupEquiv→GroupHom bridge) ST.∣ Hopf.σ 0 ∣₂ (pos 240)
        ∙ cong (pos 240 ℤ[ K ]·_) (comparison-path Octonion.projection)
        ∙ Seven.period-240 (stabilize Octonion.projection) ∙ sym (IsGroupHom.pres1 (snd bridge)))
    ∙ retEq (fst bridge) _

module Primary = Hopf.WithPeriods third-period seventh-period
