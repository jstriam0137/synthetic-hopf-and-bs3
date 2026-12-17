{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ActionProduct where

private
  module QuaternionicComparison where
    -- Compare the right action to the original marked Cayley–Dickson
    -- projection. On the flattened bundle the edge (a,b) joins a to ab.
    -- Swapping the ends and inverting a makes its right product a⁻¹(ab)
    -- equal b. The swap reverses the suspension coordinate.
    open import Cubical.Foundations.Prelude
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
      module U = Mark.Q.Hopf.Uniform
      module N = U.Endpoint.N
      module F = U.Endpoint.F
      module H = F.H
      open D using (multiply; reciprocal; unit-left; unit-right; associator; inverse-left; inverse-right)

      abstract
        -- Normalization at the unit has no effect on a unital product.
        normalized : (x y : Q) → U.multiply x y ≡ multiply x y
        normalized x y = sym (Stage.sphere3-unit-left (U.multiply x y))
          ∙ secEq N.L _ ∙ cong (λ z → Stage.sphere3-multiply z y)
            (sym (Stage.sphere3-unit-right (invEq N.R (fst N.L x))) ∙ secEq N.R _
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
      change = Σ-cong-equiv-fst {B = H.family} (invEquiv F.baseEquiv)

      chart = fst (invEquiv∙ (joinSphereEquiv∙ 3 3))
      q = fst Mark.projection-pointed
      r = fst Action.projection

      abstract
        from-mark : S₊ 7 ≃ S₊ 7
        from-mark = compEquiv (invEquiv U.totalEquiv)
          (compEquiv change (compEquiv (invEquiv flat) (compEquiv read (invEquiv chart))))

        reverse : S₊ 4 ≃ S₊ 4
        reverse = compEquiv (invEquiv F.baseEquiv) (isoToEquiv invSuspIso)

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

-- Cancel after a spare join, then descend the doubled equation
-- to S¹¹. The two sphere models may use unrelated orientations.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (idfun; _∘_)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; invEquiv∙)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv; invEq; retEq; secEq)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere²; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Join using (join; join→; inl; inr; push)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (1π')
open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-equiv)
open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)
open import TorsorDouble using (Q; module Octonions)
open import HopfAction using (hopf; module Seven)
open import SingleAction using (module Add)
open import SuspendedDouble using (Null; replace; pre; cancel; through; onto; compose-up; module Squaring)
import SuspendedDouble as SD
import ActionCancellation as AC
private module QA = QuaternionicComparison
import SyntheticGeometry.BS3.JoinDiamond as Diamond
open import LowProducts using (ν)
open import SphereChartSign using (act; module On)
open import JoinInterchange using (suspended; normalize-many)
open import SuspensionComposition using (raise; module Along)

private
  id : {A : Type₀} → A → A
  id = idfun _

  post : {X Y Z : Type₀} (f : Y → Z) {g : X → Y} → Null g → Null (f ∘ g)
  post f = T.map (λ { (z , h) → f z , λ x → cong f (h x) })

  abstract
    lift : {X Y Z : Type₀} (n : ℕ) (g : Y → Z) (f : X → Y) →
      Null (up n f) → Null (up n (g ∘ f))
    lift n g f p = replace (funExt⁻ (compose-up n g f)) (post (up n g) p)

    reindex : {X Y : Type₀} (n : ℕ) {f g : X → Y} →
      ((x : X) → f x ≡ g x) → Null (up n g) → Null (up n f)
    reindex n e = subst (λ u → Null (up n u)) (sym (funExt e))

    trivial : {T X Y : Type₀} (u : T → X → Y) (f : X → Y) →
      ((t : T) (x : X) → u t x ≡ f x) → Null (hopf u)
    trivial {T} u f p = subst (λ a → Null (hopf a)) (sym (funExt {g = λ (_ : T) → f} λ t → funExt (p t)))
      (T.∣ north , (λ
      { (inl t) → refl
      ; (inr x) → sym (merid (f x))
      ; (push t x i) → λ j → merid (f x) (i ∧ ~ j) }) ∣₁)

-- The contraction of the constant action runs along the meridian of
-- f x. The action must first be made constant as a whole family.
module Stabilize {X Y : Type₀} (P : Q → X → Y) (p : X → Y) where
  private module A = Add (S₊ 7) P

  abstract
    vanish : ((t : Q) (w : join (S₊ 7) X) → A.action t w ≡ join→ id p w) →
      Null (up 8 (hopf P))
    vanish c = cancel (compEquiv A.source (left 7 (join Q X))) (up 8 (hopf P))
      (replace (λ z → sym (natural-left 7 (hopf P) (fst A.source z))
        ∙ cong (fst (left 7 (Susp Y))) (sym (A.square z)))
        (post (fst (left 7 (Susp Y)) ∘ fst A.target) (trivial A.action (join→ id p) c)))

module Descend {X : Type₀} (e : S₊ 15 ≃ X) (p : X → S₊ 8)
  (P : Q → X → S₊ 8) (v : Q → S₊ 8 → S₊ 8)
  (m : Q → Q → Q) (l : (x : Q) → m north x ≡ x) (r : (x : Q) → m x north ≡ x)
  (comparison : (t : Q) (x : X) → P (m t t) x ≡ v t (p x)) where
  private
    module Sq = Squaring m l r
    a = chart 15 Q
    b = join→ (idfun Q) (fst e)
    h : S₊ 19 → S₊ 9
    h = hopf P ∘ b ∘ invEq a

    abstract
      diagram : (z : join Q (S₊ 15)) →
        hopf v (join→ id (p ∘ fst e) z) ≡ h (up 16 (fst Sq.sq) (fst a z))
      diagram z = sym (square z) ∙ cong (hopf P ∘ b) (sym (retEq a _)
        ∙ cong (invEq a) (natural 15 (fst Sq.sq) z))
        where
        square : (w : join Q (S₊ 15)) →
          hopf P (b (join→ (fst Sq.sq) id w)) ≡ hopf v (join→ id (p ∘ fst e) w)
        square (inl t) = refl
        square (inr x) = refl
        square (push t x i) j = merid (comparison t (fst e x) j) i

  abstract
    vanish : Null (up 8 (hopf P)) → Null (up 2 (hopf v ∘ join→ id (p ∘ fst e)))
    vanish hyp = reindex 2 diagram (through 2 (h ∘ up 16 (fst Sq.sq)) (fst a)
      (SD.double Sq.sq Sq.degree h (through 8 (hopf P) (b ∘ invEq a) hyp)))

-- The change of coordinates on the middle S¹² need not preserve
-- orientation. Push its reflection through E⁴p and absorb it at the
-- source, where either choice reflects a nullhomotopy.
module Read (p : S₊∙ 15 →∙ S₊∙ 8) (q : S₊∙ 7 →∙ S₊∙ 4)
  (v : Q → S₊ 8 → S₊ 8) (s : join Q (S₊ 8) ≃ S₊ 12) (t : S₊ 9 ≃ S₊ 9)
  (read : (z : join Q (S₊ 8)) → fst t (hopf v z) ≡ up 5 (fst q) (fst s z)) where
  private
    u = left 3 (S₊ 15)
    a = left 3 (S₊ 8)
    d = compEquiv (invEquiv a) s
    h = join→ (idfun Q) (fst p)
    f = up 4 (fst p)
    g = up 5 (fst q)
    k = hopf v ∘ h

    abstract
      adjust : (b : Bool) → fst d ≡ act 12 b → (z : join Q (S₊ 15)) →
        fst t (k z) ≡ g (f (act 19 b (fst u z)))
      adjust b eq z = read (h z) ∙ cong g (cong (fst s) (sym (retEq a _))
        ∙ funExt⁻ eq _ ∙ cong (act 12 b) (natural-left 3 (fst p) z)
        ∙ suspended 17 10 (up 3 (fst p)) b _)

      ordinary : Null (up 2 k) → Null (up 2 (g ∘ f))
      ordinary p₀ = T.rec T.squash₁ (λ { (b , e) →
        remove b (onto 2 (g ∘ f ∘ act 19 b) u
          (reindex 2 (λ z → sym (adjust b e z)) (lift 2 (fst t) k p₀))) }) (On.sign 10 d)
        where
        remove : (b : Bool) → Null (up 2 (g ∘ f ∘ act 19 b)) → Null (up 2 (g ∘ f))
        remove false p = p
        remove true p = reindex 2 (λ z → cong (g ∘ f) (sym (invSphere² 19 z)))
          (through 2 (g ∘ f ∘ act 19 true) (act 19 true) p)

  abstract
    product : Null (up 2 k) → ∣ raise 6 3 7 q ∘∙ raise 14 7 6 p ∣₂ ≡ 1π' 21
    product p₀ = cong ∣_∣₂ (sym (cong₂ _∘∙_ (normalize-many 6 3 7 q) (normalize-many 14 7 6 p)))
      ∙ SD.to-class (Along.ordinary 6 3 7 q ∘∙ Along.ordinary 14 7 6 p)
        (isConnectedSubtr 3 9 (sphereConnected 11))
        (subst Null (compose-up 2 g f) (ordinary p₀))

private
  module D = AC.D
  e = fst (invEquiv∙ (joinSphereEquiv∙ 7 7))
  v : Q → S₊ 8 → S₊ 8
  v t = suspFun (Octonions.rotate t)

  abstract
    mark : ν 6 ≡ raise 6 3 7 QA.projection
    mark = cong (raise 9 6 4) (refl {x = ν 2})

-- This applies also to the polarized multiplication used to detect
-- the odd-primary coordinates of the octonionic projection.
module For (p : join (S₊ 7) (S₊ 7) → S₊ 8)
  (base : p (fst e north) ≡ north)
  (eq : (t : Q) (w : join (S₊ 7) (S₊ 7)) →
    p (Diamond.Image.map (Octonions.rotate t) (Octonions.rotate t) w) ≡ v t (p w)) where

  projection : S₊∙ 15 →∙ S₊∙ 8
  projection = (p ∘ fst e) , base

  private
    module A = AC.Rotations (S₊ 7) AC.swap-seven p Octonions.rotate Octonions.rotate-unit eq
    module S = Stabilize A.single p
    module B = Descend e p A.single v D.multiply D.unit-left D.unit-right
      (A.twice D.multiply AC.rotate-square)
    module R = Read projection QA.projection v QA.source QA.target QA.square

  abstract
    product : ∣ ν 6 ∘∙ raise 14 7 6 projection ∣₂ ≡ 1π' 21
    product = cong ∣_∣₂ (cong (_∘∙ raise 14 7 6 projection) mark)
      ∙ R.product (B.vanish (S.vanish A.constant))

module Torsor = For Seven.H.p (cong Seven.H.p (snd (invEquiv∙ (joinSphereEquiv∙ 7 7)))) Seven.Action.equivariant
