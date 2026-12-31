{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ActionProductTrack where

-- Retain a chosen contraction of the stabilized action. There
-- are enough suspensions here to use the cancellation directly.
-- Keep the change of coordinates on the middle sphere as part
-- of the last map, so no orientation choice enters the track.

open import Cubical.Foundations.Prelude

private module Coordinates where
  -- Compare the right action to the original marked Cayley–Dickson
  -- projection. On the flattened bundle the edge (a,b) joins a to ab.
  -- Swapping the ends and inverting a makes its right product a⁻¹(ab)
  -- equal b. The swap reverses the suspension coordinate.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed using (invEquiv∙)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv;
    invEq; retEq; secEq)
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
  open import Cubical.HITs.Sn.Base using (S₊)
  open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
  open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; invSusp;
    invSuspIso; congSuspEquiv)
  open import Cubical.HITs.Join using (join; join-comm)
  import Cubical.HITs.Pushout as P
  import SyntheticGeometry.BS3.Polar.JoinMaps as JM
  import SyntheticGeometry.BS3.Selected.Closed as Closed
  import SyntheticGeometry.BS3.Selected.HopfStage as Stage
  import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
  import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
  open import HopfAction using (hopf)
  open import TorsorDouble using (Q; module Octonions)
  open import StemSeven.JamesJoin using (Suspⁿ; up)
  import CayleyDicksonPointedProjection as Mark
  open Mark public using () renaming (projection-pointed to projection)
  import QuaternionicAction as Action

  private
    module D = Supplements.Construction Polar.agreement
      using (associator; inverse-left; inverse-right; multiply; reciprocal; unit-left; unit-right)
    module U = Mark.Q.Hopf.Uniform using (module Endpoint; family; multiply; totalEquiv)

    module H = U.Endpoint.F.H
    open D using (multiply; reciprocal; unit-left; unit-right; associator; inverse-left; inverse-right)

    abstract
      -- Normalization at the unit has no effect on a unital product.
      normalized : (x y : Q) → U.multiply x y ≡ multiply x y
      normalized x y = sym (Stage.sphere3-unit-left (U.multiply x y))
        ∙ secEq U.Endpoint.N.L _ ∙ cong (λ z → Stage.sphere3-multiply z y)
          (sym (Stage.sphere3-unit-right (invEq U.Endpoint.N.R (fst U.Endpoint.N.L x))) ∙ secEq U.Endpoint.N.R _
            ∙ Stage.sphere3-unit-left x)
        ∙ Closed.multiplication-agrees x y

      cancel : (x y : Q) → multiply (reciprocal x) (multiply x y) ≡ y
      cancel x y = associator (reciprocal x) x y
        ∙ cong (λ z → multiply z y) (inverse-left x) ∙ unit-left y

      involutive : (x : Q) → reciprocal (reciprocal x) ≡ x
      involutive x = sym (unit-right (reciprocal (reciprocal x)))
        ∙ cong (multiply (reciprocal (reciprocal x))) (sym (inverse-left x))
        ∙ cancel (reciprocal x) x

      recover : (a b : Q) → Action.right (U.multiply a b) (reciprocal a) ≡ b
      recover a b = cong (multiply (reciprocal a)) (normalized a b) ∙ cancel a b

    inverse : Q ≃ Q
    inverse = isoToEquiv (iso reciprocal reciprocal involutive involutive)

    read : H.TotalSpaceHopfPush ≃ join Q Q
    read = compEquiv (isoToEquiv H.joinIso₁)
      (compEquiv (JM.map-equiv inverse (idEquiv Q)) (isoToEquiv join-comm))

    flat : H.TotalSpaceHopfPush ≃ Σ (Susp Q) H.family
    flat = H.TotalSpaceHopfPush→TotalSpace , H.isEquivTotalSpaceHopfPush→TotalSpace

    abstract
      triangle : (z : H.TotalSpaceHopfPush) →
        hopf Action.right (fst read z) ≡ invSusp (fst (fst flat z))
      triangle (P.inl a) = refl
      triangle (P.inr x) = refl
      triangle (P.push (a , b) i) j = merid (recover a b j) (~ i)

    change : Σ (S₊ 4) U.family ≃ Σ (Susp Q) H.family
    change = Σ-cong-equiv-fst {B = H.family} (invEquiv U.Endpoint.F.baseEquiv)

    chart = fst (invEquiv∙ (joinSphereEquiv∙ 3 3))
    q = fst Mark.projection-pointed
    r = fst Action.projection

    abstract
      from-mark : S₊ 7 ≃ S₊ 7
      from-mark = compEquiv (invEquiv U.totalEquiv)
        (compEquiv change (compEquiv (invEquiv flat) (compEquiv read (invEquiv chart))))

      reverse : S₊ 4 ≃ S₊ 4
      reverse = compEquiv (invEquiv U.Endpoint.F.baseEquiv) (isoToEquiv invSuspIso)

      compare : (x : S₊ 7) → r (fst from-mark x) ≡ fst reverse (q x)
      compare x = cong (hopf Action.right) (secEq chart (fst read u))
        ∙ triangle u ∙ cong (invSusp ∘ fst) (secEq flat y)
        where
        y : Σ (Susp Q) H.family
        y = fst change (invEq U.totalEquiv x)
        u : H.TotalSpaceHopfPush
        u = invEq flat y

      to-mark : S₊ 7 ≃ S₊ 7
      to-mark = invEquiv from-mark

      orient : S₊ 4 ≃ S₊ 4
      orient = invEquiv reverse

      identify : (x : S₊ 7) → fst orient (r x) ≡ q (fst to-mark x)
      identify x = cong (fst orient) (cong r (sym (secEq from-mark x)) ∙ compare (fst to-mark x))
        ∙ retEq reverse (q (fst to-mark x))

    suspend : (n : ℕ) {X Y : Type₀} → X ≃ Y → Suspⁿ n X ≃ Suspⁿ n Y
    suspend 0 p = p
    suspend (suc n) p = congSuspEquiv (suspend n p)

    lifted : (n : ℕ) (x : Suspⁿ n (S₊ 7)) →
      fst (suspend n orient) (up n r x) ≡ up n q (fst (suspend n to-mark) x)
    lifted 0 x = identify x
    lifted (suc n) north = refl
    lifted (suc n) south = refl
    lifted (suc n) (merid x i) j = merid (lifted n x j) i

  -- The unsuspended comparison also keeps track of the exact change
  -- of coordinates between the two quaternionic Hopf maps.
  module Unsuspended where
    source : S₊ 7 ≃ S₊ 7
    source = to-mark
    target : S₊ 4 ≃ S₊ 4
    target = orient
    square : (x : S₊ 7) → fst target (fst Action.projection x) ≡ fst projection (fst source x)
    square = identify

  abstract
    source : join Q (S₊ 8) ≃ S₊ 12
    source = compEquiv Action.source (suspend 5 to-mark)

    target : S₊ 9 ≃ S₊ 9
    target = compEquiv Action.target (suspend 5 orient)

    square : (z : join Q (S₊ 8)) → fst target (hopf (λ t → suspFun (Octonions.rotate t)) z)
      ≡ up 5 (fst Mark.projection-pointed) (fst source z)
    square z = cong (fst (suspend 5 orient)) (Action.square z) ∙ lifted 5 (fst Action.source z)

private module UnsquashedNull where
  -- Unbased contractions, retaining the chosen homotopy. The final
  -- adjustment to the base point uses the very same contraction at
  -- the distinguished point.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  open import Cubical.Foundations.GroupoidLaws using (rCancel; lUnit)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.HITs.Susp using (north; south; merid; suspFun)
  open import StemSeven.JamesJoin using (up)
  open import SuspendedDouble using (compose-up)

  Null : {X Y : Type₀} → (X → Y) → Type₀
  Null {X} {Y} f = Σ[ y ∈ Y ] ((x : X) → f x ≡ y)

  abstract
    replace : {X Y : Type₀} {f g : X → Y} → ((x : X) → f x ≡ g x) → Null g → Null f
    replace p (z , h) = z , λ x → p x ∙ h x

    pre : {X Y Z : Type₀} (f : X → Y) {g : Y → Z} → Null g → Null (g ∘ f)
    pre f (z , h) = z , h ∘ f

    post : {X Y Z : Type₀} (f : Y → Z) {g : X → Y} → Null g → Null (f ∘ g)
    post f (z , h) = f z , λ x → cong f (h x)

    cancel : {X Y Z : Type₀} (e : X ≃ Y) (g : Y → Z) → Null (g ∘ fst e) → Null g
    cancel e g (z , h) = z , λ x → cong g (sym (secEq e x)) ∙ h (invEq e x)

    through : {X Y Z : Type₀} (n : ℕ) (g : Y → Z) (f : X → Y) →
      Null (up n g) → Null (up n (g ∘ f))
    through n g f p = replace (funExt⁻ (compose-up n g f)) (pre (up n f) p)

    onto : {X Y Z : Type₀} (n : ℕ) (g : Y → Z) (e : X ≃ Y) →
      Null (up n (g ∘ fst e)) → Null (up n g)
    onto n g e p = replace (funExt⁻ (cong (up n) (funExt λ y → cong g (sym (secEq e y)))))
      (through n (g ∘ fst e) (invEq e) p)

    reindex : {X Y : Type₀} (n : ℕ) {f g : X → Y} → ((x : X) → f x ≡ g x) →
      Null (up n g) → Null (up n f)
    reindex n e = subst (λ u → Null (up n u)) (sym (funExt e))

    suspend : {X Y : Type₀} {f : X → Y} → Null f → Null (suspFun f)
    suspend {X} {Y} {f} (z , h) = subst (λ u → Null (suspFun u))
      (sym (funExt {g = λ (_ : X) → z} h)) (north , λ where
        north → refl
        south → sym (merid z)
        (merid x i) → λ j → merid z (i ∧ ~ j))

  private
    abstract
      adjust : {Y : Type₀} {x y z : Y} (p : x ≡ y) (q : x ≡ z) →
        PathP (λ i → ((p ∙ sym p) ∙ q) i ≡ z) q refl
      adjust {z = z} p q = subst (λ u → PathP (λ i → u i ≡ z) q refl)
        (sym (cong (_∙ q) (rCancel p) ∙ sym (lUnit q))) (λ i j → q (i ∨ j))

  abstract
    pointed : {X Y : Pointed₀} (f : X →∙ Y) → Null (fst f) → f ≡ const∙ X Y
    pointed {X} f (y , h) = ΣPathP
      (funExt (λ x → (h x ∙ sym (h (pt X))) ∙ snd f) , adjust (h (pt X)) (snd f))

open import Cubical.Foundations.Function using (idfun; _∘_)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; invEquiv∙; const∙)
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv; invEq; retEq; secEq)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Join using (join; join→; inl; inr; push)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFun∙)
open import StemSeven.JamesJoin using (left; natural-left; up)
open import TorsorDouble using (Q; module Octonions)
open import HopfAction using (hopf)
open import SingleAction using (module Add)
open import SuspendedDouble using (compose-up)
open import LowProducts using (ν)
open import SuspensionComposition using (raise; module Along)
open import JoinInterchange using (normalize-many)
open UnsquashedNull
import ActionCancellation as AC
import PolarizedProjection as P

private
  id : {A : Type₀} → A → A
  id = idfun _

  abstract
    trivial : {T X Y : Type₀} (u : T → X → Y) (f : X → Y) →
      ((t : T) (x : X) → u t x ≡ f x) → Null (hopf u)
    trivial {T} u f p = subst (λ a → Null (hopf a)) (sym (funExt {g = λ (_ : T) → f} λ t → funExt (p t)))
      (north , (λ
      { (inl t) → refl
      ; (inr x) → sym (merid (f x))
      ; (push t x i) → λ j → merid (f x) (i ∧ ~ j) }))

-- The contraction of the constant action runs along the meridian of
-- f x. The action must first be made constant as a whole family.
module Stabilize {X Y : Type₀} (P : Q → X → Y) (p : X → Y) where
  private module A = Add (S₊ 7) P using (action; source; square; target)

  abstract
    vanish : ((t : Q) (w : join (S₊ 7) X) → A.action t w ≡ join→ id p w) →
      Null (up 8 (hopf P))
    vanish c = cancel (compEquiv A.source (left 7 (join Q X))) (up 8 (hopf P))
      (replace (λ z → sym (natural-left 7 (hopf P) (fst A.source z))
        ∙ cong (fst (left 7 (Susp Y))) (sym (A.square z)))
        (post (fst (left 7 (Susp Y)) ∘ fst A.target) (trivial A.action (join→ id p) c)))

e = fst (invEquiv∙ (joinSphereEquiv∙ 7 7))
u = left 3 (S₊ 15)
a = left 3 (S₊ 8)
d = compEquiv (invEquiv a) Coordinates.source
p = P.projection
h = join→ (idfun Q) (fst p)

tail : S₊ 19 → S₊ 12
tail = fst Coordinates.source ∘ h ∘ invEq u

penultimate : S₊∙ 28 →∙ S₊∙ 21
penultimate = suspFun∙ (up 8 tail)

last : S₊∙ 29 →∙ S₊∙ 22
last = suspFun∙ (up 9 tail)

private
  module A = AC.Rotations (S₊ 7) AC.swap-seven P.H.p Octonions.rotate
    Octonions.rotate-unit P.Action.equivariant using (constant; single; twice)
  module S = Stabilize A.single P.H.p

  v : Q → S₊ 8 → S₊ 8
  v t = suspFun (Octonions.rotate t)
  k = hopf v ∘ h
  m : Q → Q
  m t = AC.D.multiply t t
  q = up 5 (fst Coordinates.projection)

  abstract
    diagram : (z : join Q (S₊ 15)) → hopf A.single (join→ m (fst e) z) ≡ k z
    diagram (inl t) = refl
    diagram (inr x) = refl
    diagram (push t x i) j = merid (A.twice AC.D.multiply AC.rotate-square t (fst e x) j) i

    first : Null (up 8 k)
    first = reindex 8 (λ z → sym (diagram z))
      (through 8 (hopf A.single) (join→ m (fst e)) (S.vanish A.constant))

    second : Null (up 8 (q ∘ tail))
    second = reindex 8 (λ z → sym (Coordinates.square (h (invEq u z))))
      (through 8 (fst Coordinates.target ∘ k) (invEq u)
        (replace (funExt⁻ (compose-up 8 (fst Coordinates.target) k)) (post (up 8 (fst Coordinates.target)) first)))

    mark : ν 14 ≡ Along.ordinary 6 3 15 Coordinates.projection
    mark = cong (raise 9 6 12) (refl {x = ν 2}) ∙ sym (normalize-many 6 3 15 Coordinates.projection)

    third : Null (fst (Along.ordinary 6 3 15 Coordinates.projection ∘∙ last))
    third = subst Null (compose-up 10 q tail) (suspend (suspend second))

abstract
  right : ν 14 ∘∙ last ≡ const∙ _ _
  right = cong (_∘∙ last) mark ∙ pointed _ third

  orientation : (z : S₊ 19) → tail z ≡ fst d (up 4 (fst p) z)
  orientation z = cong (fst Coordinates.source) (sym (retEq a _)
    ∙ cong (invEq a) (natural-left 3 (fst p) (invEq u z)
      ∙ cong (up 4 (fst p)) (secEq u z)))
