{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.QuaternionicTorsor where

-- Complete marked suspension diamonds extend along the contractible
-- total phase torsor.  Their set bound, rather than truncation of the
-- final join multiplication, supplies the base-fiber computation rule.
open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import Cubical.HITs.Sn.Properties as Sn
import SyntheticGeometry.BS3.JoinDiamond as Diamond
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
import SyntheticGeometry.BS3.Selected.HopfProjection as HP
import SyntheticGeometry.BS3.Selected.CircleCoordinates as Coord
open import SyntheticGeometry.BS3.Selected.HopfStage

private
  variable ℓ : Level

Diagram : (U : Type ℓ) → U → U → U → U → Type ℓ
Diagram U a d b c = Σ[ f ∈ ((C , S.south) →∙ (U , a)) ]
  Σ[ ie ∈ isEquiv (f .fst) ] Σ[ g ∈ ((C , C-point) →∙ (U , b)) ]
  Σ[ x ∈ fiber (f .fst) d ] (g .fst (x .fst) ≡ c)

fill-diamond : {U : Type ℓ} {a d b c : U} → Diagram U a d b c
  → Diamond.Shape.Diamond U U a d b c
fill-diamond (f , ie , g , (x , dx) , gx) = transport
  (λ i → Diamond.Shape.Diamond _ _ (f .snd i) (dx i) (g .snd i) (gx i))
  (Diamond.Image.diamond (f .fst) (g .fst) S.south x S.north x
    (Diamond.Suspension.diamond Real x))

private
  pointed-circle-maps-set : (c : C) {U : Type ℓ} (u : U) → isGroupoid U
    → isSet ((C , c) →∙ (U , u))
  pointed-circle-maps-set c {U} u groupoid = isOfHLevelRetract 2
    (λ { (f , p) → f , funExt (λ (_ : Unit) → p) })
    (λ { (f , p) → f , cong (λ h → h tt) p }) (λ _ → refl)
    (isOfHLevelPrecomposeConnected 2 1 (λ _ → U , groupoid)
      (λ (_ : Unit) → c) (isConnectedPoint 1 C-connected c) (λ _ → u))

diagram-set : {U : Type ℓ} (a d b c : U) → isGroupoid U → isSet (Diagram U a d b c)
diagram-set a d b c groupoid = isSetΣ (pointed-circle-maps-set S.south a groupoid)
  (λ f → isSetΣ (isProp→isSet (isPropIsEquiv (f .fst)))
    (λ ie → isSetΣ (pointed-circle-maps-set C-point b groupoid)
      (λ g → isSetΣ (isContr→isOfHLevel 2 (ie .equiv-proof d))
        (λ x → groupoid (g .fst (x .fst)) c))))

record Matrix (U : Type ℓ) : Type ℓ where
  field ac ad bc bd : C → U → U
open Matrix

Recipe : {U : Type ℓ} → Matrix U → Type ℓ
Recipe {U = U} r = (a b : C) (u v : U)
  → Diagram U (ac r a u) (bd r b v) (bc r b u) (ad r a v)

operation : {U : Type ℓ} (r : Matrix U) → Recipe r
  → QuaternionicSpace → J.join U U → J.join U U
operation r D (J.inl a) (J.inl u) = J.inl (ac r a u)
operation r D (J.inl a) (J.inr v) = J.inr (ad r a v)
operation r D (J.inr b) (J.inl u) = J.inr (bc r b u)
operation r D (J.inr b) (J.inr v) = J.inl (bd r b v)
operation r D (J.inl a) (J.push u v j) = J.push (ac r a u) (ad r a v) j
operation r D (J.inr b) (J.push u v j) = J.push (bd r b v) (bc r b u) (~ j)
operation r D (J.push a b i) (J.inl u) = J.push (ac r a u) (bc r b u) i
operation r D (J.push a b i) (J.inr v) = J.push (bd r b v) (ad r a v) (~ i)
operation r D (J.push a b i) (J.push u v j) = Diamond.Shape.square _ _ _ _ _ _ (fill-diamond (D a b u v)) i j

module Extend {ℓK ℓU : Level} (K : Pointed ℓK) (U : typ K → Type ℓU)
  (u₀ : U (pt K)) (total : isContr (Σ (typ K) U))
  (connected : isConnected 2 (U (pt K))) (small : isGroupoid (U (pt K)))
  (matrix : (z : typ K) → Matrix (U z)) (D : Recipe (matrix (pt K))) where
  private
    cursor : Σ (typ K) U
    cursor = pt K , u₀
    contraction : (w : Σ (typ K) U) → cursor ≡ w
    contraction = isContr→isProp total cursor
    P : Σ (typ K) U → Type ℓU
    P (z , u) = (a b : C) (v : U z)
      → Diagram (U z) (ac (matrix z) a u) (bd (matrix z) b v)
        (bc (matrix z) b u) (ad (matrix z) a v)
    seed : P cursor
    seed a b v = D a b u₀ v

  continued : (z : typ K) → Recipe (matrix z)
  continued z a b u v = subst P (contraction (z , u)) seed a b v

  based : continued (pt K) ≡ D
  based = funExt (λ a → funExt (λ b → funExt (λ u → funExt (λ v → at a b u v))))
    where
    initial : (a b : C) (v : U (pt K)) → continued (pt K) a b u₀ v ≡ D a b u₀ v
    initial a b v = cong (λ s → s a b v)
      (cong (λ p → subst P p seed)
        (isContr→isOfHLevel 2 total cursor cursor (contraction cursor) refl)
        ∙ transportRefl seed)
    at : (a b : C) (u v : U (pt K)) → continued (pt K) a b u v ≡ D a b u v
    at a b u v = Tr.rec
      (diagram-set (ac (matrix (pt K)) a u) (bd (matrix (pt K)) b v)
        (bc (matrix (pt K)) b u) (ad (matrix (pt K)) a v) small _ _)
      (λ p → subst (λ u → continued (pt K) a b u v ≡ D a b u v) p (initial a b v))
      (isConnectedPath 1 connected u₀ u .fst)

record MatrixLift {X U : Type₀} (j : X ≃ U) (r : Matrix X) (s : Matrix U) : Type₀ where
  field
    lift-ac : (a : C) (u : X) → j .fst (ac r a u) ≡ ac s a (j .fst u)
    lift-ad : (a : C) (u : X) → j .fst (ad r a u) ≡ ad s a (j .fst u)
    lift-bc : (a : C) (u : X) → j .fst (bc r a u) ≡ bc s a (j .fst u)
    lift-bd : (a : C) (u : X) → j .fst (bd r a u) ≡ bd s a (j .fst u)
open MatrixLift

module Reindex {ℓK : Level} (K : Pointed ℓK) (U : typ K → Type₀)
  (u₀ : U (pt K)) (total : isContr (Σ (typ K) U))
  (connected : isConnected 2 (U (pt K))) (small : isGroupoid (U (pt K)))
  (matrix : (z : typ K) → Matrix (U z)) where
  FamilyOperation = (z : typ K) → QuaternionicSpace → J.join (U z) (U z) → J.join (U z) (U z)
  Result : (X : Type₀) (j : X ≃ U (pt K)) (r : Matrix X) → Recipe r → Type ℓK
  Result X j r D = Σ[ F ∈ FamilyOperation ]
    ((a : QuaternionicSpace) (y : J.join X X)
      → F (pt K) a (J.join→ (j .fst) (j .fst) y) ≡ J.join→ (j .fst) (j .fst) (operation r D a y))

  reindex : (X : Type₀) (j : X ≃ U (pt K)) (r : Matrix X) (D : Recipe r)
    → MatrixLift j r (matrix (pt K)) → Result X j r D
  reindex X j = EquivJ
    (λ X j → (r : Matrix X) (D : Recipe r) → MatrixLift j r (matrix (pt K)) → Result X j r D)
    identity j
    where
    identity : (r : Matrix (U (pt K))) (D : Recipe r)
      → MatrixLift (idEquiv _) r (matrix (pt K)) → Result _ (idEquiv _) r D
    identity r D h = F , at-origin
      where
      matrix-path : r ≡ matrix (pt K)
      matrix-path i .ac a u = lift-ac h a u i
      matrix-path i .ad a u = lift-ad h a u i
      matrix-path i .bc a u = lift-bc h a u i
      matrix-path i .bd a u = lift-bd h a u i
      D′ : Recipe (matrix (pt K))
      D′ = subst Recipe matrix-path D
      module E = Extend K U u₀ total connected small matrix D′ using (continued; based)
      F : FamilyOperation
      F z = operation (matrix z) (E.continued z)
      operation-path : operation r D ≡ operation (matrix (pt K)) D′
      operation-path i = operation (matrix-path i)
        (transport-filler (cong Recipe matrix-path) D i)
      at-origin : (a : QuaternionicSpace) (y : J.join (U (pt K)) (U (pt K)))
        → F (pt K) a (J.join→ (idfun _) (idfun _) y)
          ≡ J.join→ (idfun _) (idfun _) (operation r D a y)
      at-origin a y = cong (F (pt K) a) (JM.map-id y)
        ∙ cong (λ d → operation (matrix (pt K)) d a y) E.based
        ∙ cong (λ op → op a y) (sym operation-path)
        ∙ sym (JM.map-id (operation r D a y))

original-matrix : Matrix C
original-matrix .ac = multiply
original-matrix .ad a = multiply (conjugate a)
original-matrix .bc b c = multiply c b
original-matrix .bd b d = multiply (negative d) (conjugate b)

private
  negative-equivalence : C ≃ C
  negative-equivalence = negative , subst isEquiv (sym (funExt negative-identity)) (idIsEquiv C)
  first-equivalence : (a c : C) → isEquiv (Quaternionic.Mixed.f a C-point c C-point)
  first-equivalence a c = compEquiv negative-equivalence
    (compEquiv (HP.Complex.H.left c) (HP.Complex.H.left a)) .snd

original : Recipe original-matrix
original a b c d =
  (Quaternionic.Mixed.f a b c d , Quaternionic.Mixed.first a b c d) , first-equivalence a c ,
  (Quaternionic.Mixed.g a b c d , Quaternionic.Mixed.third a b c d) ,
  (Quaternionic.Mixed.s a b c d , Quaternionic.Mixed.second a b c d) , Quaternionic.Mixed.fourth a b c d

original-operation : (x y : QuaternionicSpace) → operation original-matrix original x y ≡ quaternionic-multiply x y
original-operation (J.inl a) (J.inl c) = refl
original-operation (J.inl a) (J.inr d) = refl
original-operation (J.inr b) (J.inl c) = refl
original-operation (J.inr b) (J.inr d) = refl
original-operation (J.inl a) (J.push c d j) = refl
original-operation (J.inr b) (J.push c d j) = refl
original-operation (J.push a b i) (J.inl c) = refl
original-operation (J.push a b i) (J.inr d) = refl
original-operation (J.push a b i) (J.push c d j) = refl

module PathTorsor (K : Pointed₀) (e : (C , C-point) ≃∙ Ω K) where
  Phase : typ K → Type₀
  Phase z = pt K ≡ z
  matrix : (z : typ K) → Matrix (Phase z)
  matrix z .ac a u = e .fst .fst a ∙ u
  matrix z .ad a u = e .fst .fst (conjugate a) ∙ u
  matrix z .bc b u = e .fst .fst b ∙ u
  matrix z .bd b u = e .fst .fst (negative (conjugate b)) ∙ u
  private
    module Coordinate = Coord.Coordinates K e using (product)
    commutative : (a b : C) → multiply a b ≡ multiply b a
    commutative a b = cong decode (Sn.commS¹ (encode a) (encode b))
    fourth : (b d : C) → multiply (negative d) (conjugate b) ≡ multiply (negative (conjugate b)) d
    fourth b d = cong (λ t → multiply t (conjugate b)) (negative-identity d)
      ∙ commutative d (conjugate b)
      ∙ cong (λ t → multiply t d) (sym (negative-identity (conjugate b)))
    lifts : MatrixLift (e .fst) original-matrix (matrix (pt K))
    lifts .lift-ac = Coordinate.product
    lifts .lift-ad a = Coordinate.product (conjugate a)
    lifts .lift-bc b c = cong (e .fst .fst) (commutative c b) ∙ Coordinate.product b c
    lifts .lift-bd b d = cong (e .fst .fst) (fourth b d) ∙ Coordinate.product (negative (conjugate b)) d
    connected : isConnected 2 (Phase (pt K))
    connected = isConnectedRetractFromIso 2 (equivToIso (invEquiv (e .fst))) C-connected
    small : isGroupoid (Phase (pt K))
    small = isOfHLevelRespectEquiv 3 (e .fst) C-groupoid
    module R = Reindex K Phase refl (isContrSingl (pt K)) connected small matrix using (reindex)
    calibration = R.reindex C (e .fst) original-matrix original lifts

  abstract
    coherent : (z : typ K) → QuaternionicSpace → J.join (Phase z) (Phase z) → J.join (Phase z) (Phase z)
    coherent = calibration .fst
    at-origin : (x y : QuaternionicSpace)
      → coherent (pt K) x (J.join→ (e .fst .fst) (e .fst .fst) y)
        ≡ J.join→ (e .fst .fst) (e .fst .fst) (quaternionic-multiply x y)
    at-origin x y = calibration .snd x y
      ∙ cong (J.join→ (e .fst .fst) (e .fst .fst)) (original-operation x y)

  natural : {z z′ : typ K} (p : z ≡ z′) (x : QuaternionicSpace) (y : J.join (Phase z) (Phase z))
    → subst (λ z → J.join (Phase z) (Phase z)) p (coherent z x y)
      ≡ coherent z′ x (subst (λ z → J.join (Phase z) (Phase z)) p y)
  natural {z} p x y = J (λ z′ p → (y : J.join (Phase z) (Phase z))
    → subst (λ z → J.join (Phase z) (Phase z)) p (coherent z x y)
      ≡ coherent z′ x (subst (λ z → J.join (Phase z) (Phase z)) p y))
    (λ y → transportRefl (coherent z x y) ∙ sym (cong (coherent z x) (transportRefl y))) p y
