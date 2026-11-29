{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.WordResidue where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (isCommΩEM)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport
import SyntheticGeometry.BS3.LowerGeometry.ClassWordWitness as J
import SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup as C
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.ClassWordDifference as Difference
import SyntheticGeometry.BS3.FiniteExtensions.RelatorCoordinates as R

module Construct {ℓG ℓI ℓA ℓD : Level} (G : Group ℓG) (a c : G .fst)
  {I : Type ℓI} (words : I → W.Word)
  (relations : (i : I) → W.value G a c (words i) ≡ GroupStr.1g (G .snd))
  (A : AbGroup ℓA) (connected : isConnected 3 (typ (Ω (EM∙ A 3))))
  (D : Group ℓD) (encode : D .fst → I → Double (pt (Ω (EM∙ A 3))))
  (decode : (I → Double (pt (Ω (EM∙ A 3)))) → D .fst)
  (recover : (d : I → Double (pt (Ω (EM∙ A 3)))) (i : I) → encode (decode d) i ≡ d i)
  (diff : (d e : D .fst) (i : I) → sym (encode e i) ∙ encode d i
    ≡ encode (GroupStr._·_ (D .snd) d (GroupStr.inv (D .snd) e)) i) where
  private
    Z = EM∙ A 3
    Y = Ω Z
    level-Y : isOfHLevel 4 (typ Y)
    level-Y = Tr.isOfHLevelTrunc 5 (pt Z) (pt Z)
    module Witness = J.Witnesses G a c words Y level-Y using (witness; module Values)
    module Subtract = Difference.Difference G a c words relations Z level-Y connected
      using (subtract; subtract-witness)
  H2 : Group (ℓ-max ℓG ℓA)
  H2 = AbGroup→Group (C.second (EM.EM₁ G) A)
  private module H = GroupStr (H2 .snd)

  witness : H2 .fst → D .fst → Type (ℓ-max ℓI (ℓ-max ℓG ℓA))
  witness x d = Witness.witness x (encode d)
  any : (x : H2 .fst) → PT.∥ Σ[ d ∈ D .fst ] witness x d ∥₁
  any x = PT.map (λ { (t , ht) → decode t ,
    subst (Witness.witness x) (sym (funExt (recover t))) ht })
    (Witness.Values.exists-values relations connected x)
  private
    swap : (x y : H2 .fst) → Subtract.subtract y x ≡ H._·_ x (H.inv y)
    swap = ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f g → cong ST.∣_∣₂ (funExt (λ b → isCommΩEM {G = A} 2 (sym (g b)) (f b))))
  close : {x y : H2 .fst} {d e : D .fst} → witness x d → witness y e
    → witness (H._·_ x (H.inv y)) (GroupStr._·_ (D .snd) d (GroupStr.inv (D .snd) e))
  close {x} {y} {d} {e} hx hy =
    subst (Witness.witness (H._·_ x (H.inv y))) (funExt (diff d e))
      (subst (λ z → Witness.witness z (λ i → sym (encode e i) ∙ encode d i)) (swap x y)
        (Subtract.subtract-witness y x (encode e) (encode d) hy hx))
  residue : ((x : H2 .fst) (d : D .fst) → witness x d → R.Even D d → x ≡ H.1g)
    → R.Residue H2 D (ℓ-max ℓI (ℓ-max ℓG ℓA))
  R.witness (residue detect) = witness
  R.lifts (residue detect) = any
  R.difference (residue detect) hx hy = PT.∣ close hx hy ∣₁
  R.detects (residue detect) {g} {d} = detect g d
