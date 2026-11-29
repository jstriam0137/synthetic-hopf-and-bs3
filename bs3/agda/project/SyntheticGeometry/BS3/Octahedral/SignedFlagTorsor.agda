{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SignedFlagTorsor where

-- The actual common marking becomes rigid after choosing one of its
-- two signs.  The proof uses the literal 24-element rotation action.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_; _and_; isSetBool)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
import SyntheticGeometry.BS3.Octahedral.BooleanReflection as B
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.LowerGeometry.RigidOrbit as Rigid
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; two-point-origin)
import Cubical.Functions.Fibration as Fib
open import SyntheticGeometry.BS3.Polar.PlaneCofiber using (marked-contractible)

private
  search : (n : ℕ) → (FC.Fin n → R.Rotation) → (R.Rotation → Bool) → R.Rotation
  search zero f test = R.identity
  search (suc n) f test = if test (f FC.fzero) then f FC.fzero
    else search n (f ∘ FC.fsuc) test
  pole : A.Vertex
  pole = A.z-axis , true
  action : R.Rotation → A.Vertex × O.Diagonal
  action r = R.act r pole , O.diagonal-act r O.main-diagonal
  eq : (A.Vertex × O.Diagonal) → (A.Vertex × O.Diagonal) → Bool
  eq (v , d) (w , e) = A.vertex-eqb v w and O.diagonal-eqb d e
  eq-sound : (u v : A.Vertex × O.Diagonal) → eq u v ≡ true → u ≡ v
  eq-sound (v , d) (w , e) h = cong₂ _,_
    (A.vertex-eqb-sound v w (FC.both-true _ _ h .fst))
    (O.diagonal-eqb-sound d e (FC.both-true _ _ h .snd))

  abstract
    carrying : A.Vertex → O.Diagonal → R.Rotation
    carrying (i , s) (d , e) with FC.toℕ i | s | d | e
    ... | 0 | true | true | true = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 0
    ... | 0 | true | true | false = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 2
    ... | 0 | true | false | true = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 3
    ... | 0 | true | false | false = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 1
    ... | 0 | false | true | true = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 0
    ... | 0 | false | true | false = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 2
    ... | 0 | false | false | true = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 3
    ... | 0 | false | false | false = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 1
    ... | 1 | true | true | true = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 0
    ... | 1 | true | true | false = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 2
    ... | 1 | true | false | true = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 3
    ... | 1 | true | false | false = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 1
    ... | 1 | false | true | true = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 0
    ... | 1 | false | true | false = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 2
    ... | 1 | false | false | true = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 3
    ... | 1 | false | false | false = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 1
    ... | _ | true | true | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | _ | true | true | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 2
    ... | _ | true | false | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 3
    ... | _ | true | false | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 1
    ... | _ | false | true | true = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 0
    ... | _ | false | true | false = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 2
    ... | _ | false | false | true = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 3
    ... | _ | false | false | false = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 1
    carries : (v : A.Vertex) (d : O.Diagonal) → action (carrying v d) ≡ (v , d)
    carries v d = B.check-equality (B.product-exhaustion A.vertex-exhaustion O.diagonal-exhaustion)
      eq eq-sound (λ { (v , d) → action (carrying v d) }) (idfun _) refl (v , d)
    unique : (r : R.Rotation) → r ≡ carrying (action r .fst) (action r .snd)
    unique = B.check-equality R.rotation-exhaustion R.rotation-eqb R.rotation-eqb-sound
      (idfun _) (λ r → carrying (action r .fst) (action r .snd)) refl
    unit-carry : carrying pole O.main-diagonal ≡ R.identity
    unit-carry = refl

  signed-labels-fiber : (T : TwoPointSets) → T .fst ≃ (T ≡ two-point-origin)
  signed-labels-fiber T = compEquiv (invEquiv (Fib.fiberEquiv fst T))
    (compEquiv (Σ-contractFst marked-contractible)
      (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))))

Marked : C.Base → Type₀
Marked U = C.Vertices U × O.Diagonals U
SignedFlags : Type₁
SignedFlags = Σ C.Base Marked
FlagBase : Type₁
FlagBase = Σ[ U ∈ C.Base ] C.Axes U × O.Diagonals U

private
  v0 = invEq C.vertices-at-origin pole
  d0 = invEq O.diagonals-at-origin O.main-diagonal
  origin : SignedFlags
  origin = C.origin , v0 , d0
  coordinates : Marked C.origin ≃ (A.Vertex × O.Diagonal)
  coordinates = Σ-cong-equiv C.vertices-at-origin (λ _ → O.diagonals-at-origin)
  marked-origin-set : isSet (Marked C.origin)
  marked-origin-set = isOfHLevelRespectEquiv 2 (invEquiv coordinates)
    (isSet× (isSet× FC.isSetFin isSetBool) (isSet× isSetBool isSetBool))
  origin-read : coordinates .fst (v0 , d0) ≡ (pole , O.main-diagonal)
  origin-read = cong₂ _,_ (secEq C.vertices-at-origin pole)
    (secEq O.diagonals-at-origin O.main-diagonal)
  monodromy : (r : R.Rotation) → coordinates .fst (subst Marked (C.T.turn r) (v0 , d0)) ≡ action r
  monodromy r = cong₂ _,_
    (C.vertex-monodromy r v0 ∙ cong (R.act r) (secEq C.vertices-at-origin pole))
    (C.T.turn-on-coordinates O.diagonal-act r d0
      ∙ cong (O.diagonal-act r) (secEq O.diagonals-at-origin O.main-diagonal))

  orbit : R.Rotation ≃ (A.Vertex × O.Diagonal)
  orbit = isoToEquiv (iso action (λ { (v , d) → carrying v d })
    (λ { (v , d) → carries v d }) (λ r → sym (unique r)))

abstract
  signed-flags-contractible : isContr SignedFlags
  signed-flags-contractible = Rigid.Contract.contraction Marked (v0 , d0)
    (A.Vertex × O.Diagonal) coordinates orbit monodromy

labels : FlagBase → TwoPointSets
labels (U , i , d) = C.Signs U i , C.signs-locally U i

signs-over-flags : Iso (Σ[ m ∈ FlagBase ] labels m .fst) SignedFlags
Iso.fun signs-over-flags ((U , i , d) , (v , p)) = U , v , d
Iso.inv signs-over-flags (U , v , d) = (U , C.forget-sign U v , d) , v , refl
Iso.sec signs-over-flags _ = refl
Iso.ret signs-over-flags ((U , i , d) , (v , p)) k = (U , p k , d) , v , (λ j → p (k ∧ j))

abstract
  labels-is-equiv : isEquiv labels
  labels-is-equiv .equiv-proof T = PT.rec {P = isContr (fiber labels T)} isPropIsContr
    (λ e → subst (λ T → isContr (fiber labels T))
      (sym (Σ≡Prop (λ _ → PT.squash₁) (ua e))) at-origin) (T .snd)
    where
    at-origin : isContr (fiber labels two-point-origin)
    at-origin = isOfHLevelRespectEquiv 0
      (compEquiv {A = SignedFlags} {B = Σ[ m ∈ FlagBase ] labels m .fst}
        {C = fiber labels two-point-origin}
        (invEquiv (isoToEquiv signs-over-flags))
        (Σ-cong-equiv-snd {A = FlagBase} {B = λ m → labels m .fst}
          {B' = λ m → labels m ≡ two-point-origin}
          (λ m → signed-labels-fiber (labels m)))) signed-flags-contractible

classifier : FlagBase ≃ TwoPointSets
classifier = labels , labels-is-equiv
