{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.AxialSignMap where

-- The actual axial polar map is onto on fundamental groups, and its
-- signed marking cover lies in the kernel.  Only the produced polar
-- chart and the actual connected signed-mark total are used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (group-action-on-paths)
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; Plane)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.Assembly using (chart-on-frames)
open import SyntheticGeometry.BS3.Polar.FramePlane using (polar-frame-plane)
open import SyntheticGeometry.BS3.Polar.SignDetection using (polar-forget-signs)
open import SyntheticGeometry.BS3.Polar.LoopLifting using (sign-classifier-connected)
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops as Oriented
import SyntheticGeometry.BS3.Octahedral.AxisPolarChart as Charts
import SyntheticGeometry.BS3.LowerGeometry.PolarCharacterLaws as Laws

Signs : F.Marks.Axial → Type₀
Signs ((U , t) , i) = C.Signs U i
Signed : Type₁
Signed = Σ F.Marks.Axial Signs

signed-reorder : Iso Signed Oriented.Oriented
signed-reorder .Iso.fun (((U , t) , i) , v , p) = (U , t) , v
signed-reorder .Iso.inv ((U , t) , v) = ((U , t) , C.forget-sign U v) , v , refl
signed-reorder .Iso.sec _ = refl
signed-reorder .Iso.ret (((U , t) , i) , v , p) j = ((U , t) , p j) , v , (λ k → p (j ∧ k))

labels : F.Marks.Axial → TwoPointSets
labels ((U , t) , i) = C.Signs U i , C.signs-locally U i

polar-map : F.Marks.Axial → polar-frame-total
polar-map ((U , t) , i) = Charts.axis-polar-chart U i .fst ,
  chart-on-frames (Charts.axis-polar-chart U i) .fst t

plane-map : F.Marks.Axial → Plane
plane-map = polar-frame-plane .fst ∘ polar-map

abstract
  labels-connected : isConnectedFun 2 labels
  labels-connected = sign-classifier-connected labels
    (isConnectedRetractFromIso 2 signed-reorder Oriented.oriented-connected)

  onto : (a : F.Marks.Axial) (g : πGr 0 (Plane , plane-map a) .fst)
    → PT.∥ fiber (group-action-on-paths plane-map a .fst) g ∥₁
  onto a = Laws.post-onto polar-map polar-frame-plane a
    (Laws.onto-from-labels polar-map labels-connected a)

  kernel : (s : Signed) (g : πGr 0 (Signed , s) .fst)
    → group-action-on-paths plane-map (s .fst) .fst
        (group-action-on-paths fst s .fst g)
      ≡ GroupStr.1g (πGr 0 (Plane , plane-map (s .fst)) .snd)
  kernel s = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ p → cong (ST.map (cong (polar-frame-plane .fst)))
      (Laws.kills-from-labels (polar-map ∘ fst) snd s ST.∣ p ∣₂))
