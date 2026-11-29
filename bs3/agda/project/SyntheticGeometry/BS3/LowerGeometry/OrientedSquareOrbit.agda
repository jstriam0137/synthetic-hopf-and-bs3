{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.OrientedSquareOrbit where

-- Over the actual oriented-pole marking, the whole square equator is
-- a circle.  This uses the free rotation orbit of orthogonal poles;
-- the circle is obtained from that marked total itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Unit using (Unit; tt; isContr→≃Unit)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.S1 using (S¹)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Susp as Susp
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.OrthogonalPolePairs as Pairs
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.AxisPolygonOrientation as O
import SyntheticGeometry.Cellular.LowerOrbit.SigmaPushout as Total

Marks : Type₁
Marks = Σ C.Base C.Vertices
axial : (m : Marks) → C.Axes (m .fst)
axial (U , p) = C.forget-sign U p
sign : (m : Marks) → C.Signs (m .fst) (axial m)
sign (U , p) = p , refl
module Shape (m : Marks) = Cells.Model (C.Axes (m .fst)) (C.Signs (m .fst)) (axial m)
  using (Corner; Side; Dart; Polygon)
Corner Side Dart Polygon : Marks → Type₀
Corner m = Shape.Corner m
Side m = Shape.Side m
Dart m = Shape.Dart m
Polygon m = Shape.Polygon m

private
  corners-as-pairs : Iso (Σ Marks Corner) (Σ C.Base Pairs.Marked)
  Iso.fun corners-as-pairs ((U , p) , ((j , n) , (q , h))) =
    U , p , q , λ e → n (sym h ∙ sym e)
  Iso.inv corners-as-pairs (U , p , q , d) =
    (U , p) , ((C.forget-sign U q , λ u → d (sym u)) , (q , refl))
  Iso.sec corners-as-pairs (U , p , q , d) k = U , p , q ,
    isProp¬ (C.forget-sign U p ≡ C.forget-sign U q)
      (λ e → d (sym (refl ∙ sym e))) d k
  Iso.ret corners-as-pairs ((U , p) , ((j , n) , (q , h))) k =
    (U , p) , ((h k , isProp→PathP (λ k → isProp¬ (h k ≡ C.forget-sign U p))
      (λ u → n (sym h ∙ sym (sym u))) n k) , (q , λ t → h (k ∧ t)))

corner-total-contractible : isContr (Σ Marks Corner)
corner-total-contractible = isOfHLevelRespectEquiv 0 (invEquiv (isoToEquiv corners-as-pairs))
  Pairs.pairs-contractible

private
  keep-true : {ℓ : Level} (V : Type ℓ) → (Σ[ p ∈ V × Bool ] p .snd ≡ true) ≃ V
  keep-true V = isoToEquiv (iso (λ p → p .fst .fst)
    (λ v → (v , true) , refl) (λ _ → refl)
    (λ { ((v , b) , p) k → (v , p (~ k)) , (λ j → p (~ k ∨ j)) }))
  positive-part : {ℓ : Level} {D V : Type ℓ} (e : D ≃ (V × Bool))
    → (Σ[ d ∈ D ] e .fst d .snd ≡ true) ≃ V
  positive-part {V = V} e = compEquiv (Σ-cong-equiv-fst e) (keep-true V)

module Oriented (m : Marks) where
  private
    module Bits = O.Marked (m .fst) (axial m) (sign m) using
      (corner-map; side-map; corner-bit-is-equiv; side-bit-is-equiv; corner-of)
  left : Dart m → Corner m
  left = Bits.corner-of
  right : Dart m → Side m
  right = fst
  side-corner : Side m ≃ Corner m
  side-corner = compEquiv (invEquiv (positive-part (Bits.side-map , Bits.side-bit-is-equiv)))
    (positive-part (Bits.corner-map , Bits.corner-bit-is-equiv))
  dart-bits : Dart m ≃ (Corner m × Bool)
  dart-bits = Bits.corner-map , Bits.corner-bit-is-equiv
  polygon-pushout : Polygon m ≃ P.Pushout left right
  polygon-pushout = Total.Bipartite.equivalence left right

side-total-contractible : isContr (Σ Marks Side)
side-total-contractible = isOfHLevelRespectEquiv 0
  (invEquiv (Σ-cong-equiv-snd Oriented.side-corner)) corner-total-contractible

private
  pairing : Iso (Σ[ m ∈ Marks ] Corner m × Bool) ((Σ Marks Corner) × Bool)
  Iso.fun pairing (m , c , b) = (m , c) , b
  Iso.inv pairing ((m , c) , b) = m , c , b
  Iso.sec pairing _ = refl
  Iso.ret pairing _ = refl

dart-total-bits : (Σ Marks Dart) ≃ Bool
dart-total-bits = compEquiv (Σ-cong-equiv-snd Oriented.dart-bits)
  (compEquiv (isoToEquiv pairing) (Σ-contractFst corner-total-contractible))

private
  module Family = Total.Family Corner Side Dart Oriented.left Oriented.right using
    (total-left; total-right; equivalence)
  total-pushout : (Σ Marks Polygon) ≃ P.Pushout Family.total-left Family.total-right
  total-pushout = compEquiv (Σ-cong-equiv-snd Oriented.polygon-pushout) Family.equivalence
  total-suspension : (Σ Marks Polygon) ≃ Susp.Susp Bool
  total-suspension = compEquiv total-pushout
    (compEquiv (P.pushoutEquiv Family.total-left Family.total-right (λ _ → tt) (λ _ → tt)
      dart-total-bits (isContr→≃Unit corner-total-contractible) (isContr→≃Unit side-total-contractible)
      refl refl) P.PushoutSusp≃Susp)

square-total : (Σ Marks Polygon) ≃ S¹
square-total = compEquiv total-suspension (invEquiv Susp.S¹≃SuspBool)

actual-equator-total : (Σ[ m ∈ Marks ] AP.axis-equator (m .fst) (axial m)) ≃ S¹
actual-equator-total = compEquiv (invEquiv (Σ-cong-equiv-snd (λ m → E.axis-subdivision (m .fst) (axial m))))
  square-total
