{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ConcreteWordResidues where

-- All three residue structures are produced for the actual degree-two
-- class groups, over arbitrary same-universe abelian coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; EH)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import SyntheticGeometry.Cellular.EMRecognition as Recognition
import SyntheticGeometry.BS3.LowerGeometry.WordClassDetection as D
import SyntheticGeometry.BS3.LowerGeometry.WordResidue as Words
import SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup as C
import SyntheticGeometry.BS3.LowerGeometry.RelatorWords as Words
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P
import SyntheticGeometry.BS3.FiniteExtensions.RelatorCoordinates as R

module Coefficients {ℓ : Level} (A : AbGroup ℓ) where
  Z : Pointed ℓ
  Z = EM∙ A 3
  Y : Pointed ℓ
  Y = Ω Z
  level-Y : isOfHLevel 4 (typ Y)
  level-Y = Tr.isOfHLevelTrunc 5 (pt Z) (pt Z)
  connected-Y : isConnected 3 (typ Y)
  connected-Y = isConnectedPath 3 (isConnectedEM 3) (pt Z) (pt Z)
  coefficient : AbGroup ℓ
  coefficient = Recognition.DoubleLoops.coefficient Y level-Y
  K : Group ℓ
  K = AbGroup→Group coefficient
  pair : Group ℓ
  pair = DirProd K K
  single : K .fst → Unit → K .fst
  single v _ = v
  double : pair .fst → Bool → K .fst
  double v = Words.choose (v .fst) (v .snd)
  read-pair : (Bool → K .fst) → pair .fst
  read-pair d = d true , d false
  private
    module Detect = D.Results Y level-Y using (sign-null; binary-null; axial-null; axial-even)
    scalar-diff : (d e : K .fst) (i : Unit) → sym (single e i) ∙ single d i
      ≡ GroupStr._·_ (K .snd) d (GroupStr.inv (K .snd) e)
    scalar-diff d e _ = EH {A = Y} 0 (sym e) d
    recover : (d : Bool → K .fst) (i : Bool) → double (read-pair d) i ≡ d i
    recover d true = refl
    recover d false = refl
    pair-diff : (d e : pair .fst) (i : Bool) → sym (double e i) ∙ double d i
      ≡ double (GroupStr._·_ (pair .snd) d (GroupStr.inv (pair .snd) e)) i
    pair-diff d e true = EH {A = Y} 0 (sym (e .fst)) (d .fst)
    pair-diff d e false = EH {A = Y} 0 (sym (e .snd)) (d .snd)
    module Sign = Words.Construct BoolGroup false true D.sign-words D.sign-relations
      A connected-Y K single (λ d → d tt) (λ d → λ { tt → refl }) scalar-diff using (H2; witness; residue)
    module Binary = Words.Construct B.binary-octahedral-group B.a B.c D.binary-words D.binary-relations
      A connected-Y K single (λ d → d tt) (λ d → λ { tt → refl }) scalar-diff using (H2; witness; residue)
    module Axis = Words.Construct S.Q16 P.axial P.edge-q D.axial-words D.axial-relations
      A connected-Y pair double read-pair recover pair-diff using (H2; witness; residue)
  cyclic : R.Residue Sign.H2 K ℓ
  cyclic = Sign.residue (λ z d w even → Detect.sign-null z (single d) w (λ _ → even))
  binary : R.Residue Binary.H2 K ℓ
  binary = Binary.residue (λ z d w even → Detect.binary-null z (single d) w (λ _ → even))
  axial : R.Residue Axis.H2 pair ℓ
  axial = Axis.residue (λ z d w even → Detect.axial-null z (double d) w (halves d even))
    where
    halves : (d : pair .fst) → R.Even pair d → (i : Bool) → D.Half (double d i)
    halves d even true = PT.map (λ { ((x , y) , square) → x , cong fst square }) even
    halves d even false = PT.map (λ { ((x , y) , square) → y , cong snd square }) even
  null-even : (d : pair .fst) → R.witness axial (GroupStr.1g (Axis.H2 .snd)) d → R.Even pair d
  null-even d w = PT.rec PT.squash₁
    (λ { (x , hx) → PT.map (λ { (y , hy) → (x , y) , ΣPathP (hx , hy) }) (each false) }) (each true)
    where
    each : (i : Bool) → D.Half (double d i)
    each = Detect.axial-even _ (double d) w refl
