{-# OPTIONS --safe --cubical --guardedness #-}
module SphereDual where

-- Compare Sʳ with the space of pointed maps Sᵈ → Sᵈ⁺ʳ by iterated
-- Freudenthal. The chart below starts at r + 1, so that r = 0
-- already denotes a connected sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousProd; →∙Homogeneous≡)
open import Cubical.Data.Sigma using (≡-×; ΣPathP)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +∸)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π-rUnit; ∙Π-lUnit; ∙Π∘∙; Ω→SphereMap; Ω→SphereMap∙; isEquiv-Ω→SphereMap)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMapΩ∙; suspMapΩ-connected; isNatural-Ω→SphereMap∙)
open import Cubical.Homotopy.Connected using (isConnectedCong; isConnectedSuc→isSurjection; isConnectedFun; isConnectedFun≤; isConnectedFunCancel;
  isConnectedId; isConnectedComp; isConnectedΩ^→; isEquiv→isConnected)
open import HigherStems.ScalarComposition using (degree; pinchMultiple)
import TodaLifting
import TodaReversal

sphere : ℕ → Pointed₀
sphere r = S₊∙ (suc r)

module Sphere (r : ℕ) where
  loops : (d : ℕ) → sphere r →∙ (Ω^ d) (sphere (d + r))
  loops zero = idfun∙ (sphere r)
  loops (suc d) = suspMapΩ∙ {A = sphere (d + r)} d ∘∙ loops d

  chart : (d : ℕ) → sphere r →∙ (S₊∙ d →∙ sphere (d + r) ∙)
  chart d = Ω→SphereMap∙ d ∘∙ loops d

  private
    reach = suc r + suc r

    bound : (d : ℕ) → reach ≤ ((suc (d + r) + suc (d + r)) ∸ d)
    bound d = d , sym (cong (_∸ d) expand ∙ +∸ (d + reach) d)
      where
      expand : suc (d + r) + suc (d + r) ≡ (d + reach) + d
      expand = solveℕ!

    abstract
      loop-connected : (d : ℕ) → isConnectedFun reach (fst (loops d))
      loop-connected zero = isConnectedId
      loop-connected (suc d) = isConnectedComp _ (fst (loops d)) reach
        (isConnectedFun≤ reach _ _ (bound d)
          (suspMapΩ-connected (d + r) d {A = sphere (d + r)} (sphereConnected (suc (d + r)))))
        (loop-connected d)

  abstract
    connected : (d : ℕ) → isConnectedFun (suc r + suc r) (fst (chart d))
    connected d = isConnectedComp (Ω→SphereMap d) (fst (loops d)) reach
      (isEquiv→isConnected _ (isEquiv-Ω→SphereMap d) reach) (loop-connected d)

-- A sphere in the source costs its dimension in connectivity.
abstract
  post-connected : {X Y : Pointed₀} (f : X →∙ Y) (hom : isHomogeneous Y)
    (n k : ℕ) → 2 ≤ (suc n ∸ k) → isConnectedFun (suc n) (fst f) →
    isConnectedFun 2 (fst (post∘∙ (S₊∙ k) f))
  post-connected {X} {Y} f hom n k range conn =
    isConnectedFunCancel (Ω→SphereMap k) (f ∘∙_) 1
      (isEquiv→isConnected _ (isEquiv-Ω→SphereMap k) 1)
      (subst (isConnectedFun 2) (sym (cong fst (isNatural-Ω→SphereMap∙ X Y hom f k)))
        (isConnectedComp (Ω→SphereMap k) (fst (Ω^→ k f)) 2
          (isEquiv→isConnected _ (isEquiv-Ω→SphereMap k) 2)
          (isConnectedFun≤ 2 _ _ range (isConnectedΩ^→ n k f conn))))

  maps-connected : (r d k : ℕ) → 2 ≤ ((suc r + suc r) ∸ k) →
    isConnectedFun 2 (fst (post∘∙ (S₊∙ k) (Sphere.chart r (suc (suc d)))))
  maps-connected r d k range = post-connected (Sphere.chart r (suc (suc d))) hom (r + suc r) k range
      (Sphere.connected r (suc (suc d)))
    where
    hom : isHomogeneous (S₊∙ (suc (suc d)) →∙ sphere (suc (suc d) + r) ∙)
    hom = TodaReversal.Dual.homogeneous (sphere (suc (suc d) + r)) (sphere d)

  lifts : (r d k : ℕ) → 2 ≤ ((suc r + suc r) ∸ k) →
    TodaLifting.LiftsNull (S₊∙ k) (Sphere.chart r (suc (suc d)))
  lifts r d k range = TodaLifting.connected (S₊∙ k) (Sphere.chart r (suc (suc d)))
    (maps-connected r d k range)

  faithful : {X Y : Type₀} (f : X → Y) → isConnectedFun 2 f →
    (x y : ST.∥ X ∥₂) → ST.map f x ≡ ST.map f y → x ≡ y
  faithful {X} f conn = ST.elim2 (λ x y → isProp→isSet (unique x y))
    (λ x y p → T.rec (ST.squash₂ _ _) (λ eq →
      T.rec (ST.squash₂ _ _) (λ r → cong ∣_∣₂ (fst r))
        (isConnectedSuc→isSurjection (isConnectedCong 1 f conn {x} {y}) eq))
      (Iso.fun ST.PathIdTrunc₀Iso p))
    where
    unique : (x y : ST.∥ X ∥₂) → isProp (ST.map f x ≡ ST.map f y → x ≡ y)
    unique x y p q = funExt λ _ → ST.squash₂ x y _ _

-- On maps from a sphere into a sphere mapping space, the two integer
-- actions agree before passing to homotopy classes.
module Degree (W : Pointed₀) (m n : ℕ) where
  private
    S = sphere (suc m)
    X = S →∙ W ∙
    Y = sphere n
    hom : isHomogeneous X
    hom = TodaReversal.Dual.homogeneous W (sphere m)

    μ : (X ×∙ X) →∙ X
    μ = (λ z → ∙Π (fst z) (snd z)) , ∙Π-rUnit (pt X)

    first second : (X ×∙ X) →∙ X
    first = fst , refl
    second = snd , refl

    pair : (Y →∙ X) → (Y →∙ X) → Y →∙ (X ×∙ X)
    pair f g = (λ x → fst f x , fst g x) , ≡-× (snd f) (snd g)

    zero-map = const∙ Y X

    module At (f g : Y →∙ X) where
      a = pair f zero-map
      b = pair zero-map g

      abstract
        diagonal : ∙Π a b ≡ pair f g
        diagonal = →∙Homogeneous≡ (isHomogeneousProd hom hom)
          (funExt λ y → ≡-× (cong (λ u → fst u y) left) (cong (λ u → fst u y) right))
          where
          left : first ∘∙ ∙Π a b ≡ f
          left = ∙Π∘∙ n a b first ∙ cong₂ ∙Π
            (→∙Homogeneous≡ hom refl) (→∙Homogeneous≡ hom refl) ∙ ∙Π-rUnit f
          right : second ∘∙ ∙Π a b ≡ g
          right = ∙Π∘∙ n a b second ∙ cong₂ ∙Π
            (→∙Homogeneous≡ hom refl) (→∙Homogeneous≡ hom refl) ∙ ∙Π-lUnit g

        pointwise : μ ∘∙ pair f g ≡ ∙Π f g
        pointwise = cong (μ ∘∙_) (sym diagonal) ∙ ∙Π∘∙ n a b μ
          ∙ cong₂ ∙Π (→∙Homogeneous≡ hom (funExt λ y → ∙Π-rUnit (fst f y)))
              (→∙Homogeneous≡ hom (funExt λ y → ∙Π-lUnit (fst g y)))

    abstract
      inner : (k : ℕ) (u : S →∙ W) → u ∘∙ degree (suc m) k ≡ pinchMultiple k u
      inner zero u = snd (post∘∙ S u)
      inner (suc k) u = ∙Π∘∙ (suc m) (idfun∙ S) (degree (suc m) k) u
        ∙ cong₂ ∙Π (∘∙-idˡ u) (inner k u)

      outer : (k : ℕ) (f : Y →∙ X) → f ∘∙ degree n k ≡ pinchMultiple k f
      outer zero f = snd (post∘∙ Y f)
      outer (suc k) f = ∙Π∘∙ n (idfun∙ Y) (degree n k) f
        ∙ cong₂ ∙Π (∘∙-idˡ f) (outer k f)

      multiple : (k : ℕ) (f : Y →∙ X) (y : typ Y) →
        pinchMultiple k (fst f y) ≡ fst (pinchMultiple k f) y
      multiple zero f y = refl
      multiple (suc k) f y = cong (∙Π (fst f y)) (multiple k f y)
        ∙ cong (λ u → fst u y) (At.pointwise f (pinchMultiple k f))

  abstract
    commute : (k : ℕ) (f : Y →∙ X) →
      TodaReversal.Dual.pre W (degree (suc m) k) ∘∙ f ≡ f ∘∙ degree n k
    commute k f = →∙Homogeneous≡ hom (funExt λ y → inner k (fst f y) ∙ multiple k f y)
      ∙ sym (outer k f)

-- A period of f is also a period of its action on any spherical family
-- of test maps. This uses the comparison of the two integer actions.
abstract
  period : {B W : Pointed₀} (m n k : ℕ) (f : sphere (suc m) →∙ B)
    (u : sphere n →∙ (B →∙ W ∙)) →
    ∣ f ∘∙ degree (suc m) k ∣₂ ≡ ∣ const∙ (sphere (suc m)) B ∣₂ →
    ∣ (TodaReversal.Dual.pre W f ∘∙ u) ∘∙ degree n k ∣₂ ≡
      ∣ const∙ (sphere n) (sphere (suc m) →∙ W ∙) ∣₂
  period {B} {W} m n k f u p = cong ∣_∣₂
    (sym (Degree.commute W m n k (pre f ∘∙ u)) ∙ →∙Homogeneous≡ hom
      (funExt λ y → ∘∙-assoc (fst u y) f (degree (suc m) k)))
    ∙ cong (ST.map (λ a → pre a ∘∙ u)) p
    ∙ cong ∣_∣₂ (→∙Homogeneous≡ hom (funExt λ y → snd (post∘∙ (sphere (suc m)) (fst u y))))
    where
    open TodaReversal.Dual W
    hom : isHomogeneous (sphere (suc m) →∙ W ∙)
    hom = homogeneous (sphere m)

-- When a marked class is the unique nonzero class of a given period,
-- the chart comparison reduces to a nonvanishing test.
module Mark {X Y : Pointed₀} (m k : ℕ) (v : X →∙ Y) (w : sphere m →∙ X)
  (conn : isConnectedFun 2 (fst (post∘∙ (sphere m) v)))
  (unique : (a : sphere m →∙ X) → ∣ a ∘∙ degree m k ∣₂ ≡ ∣ const∙ (sphere m) X ∣₂ →
    (∣ a ∣₂ ≡ ∣ const∙ (sphere m) X ∣₂) ⊎ (∣ a ∣₂ ≡ ∣ w ∣₂)) where

  private
    zero-map = const∙ (sphere m) X
    zero' = const∙ (sphere m) Y

  abstract
    identify : (b : sphere m →∙ Y) →
      ∣ b ∘∙ degree m k ∣₂ ≡ ∣ zero' ∣₂ → ¬ ∣ b ∣₂ ≡ ∣ zero' ∣₂ →
      ∣ b ∣₂ ≡ ∣ v ∘∙ w ∣₂
    identify b killed nz = T.rec (ST.squash₂ _ _) (λ { (a , p) →
      Sum.rec
        (λ q → Empty.rec (nz (sym (cong ∣_∣₂ p) ∙ cong (ST.map (v ∘∙_)) q ∙
          cong ∣_∣₂ (snd (post∘∙ (sphere m) v)))))
        (λ q → sym (cong ∣_∣₂ p) ∙ cong (ST.map (v ∘∙_)) q)
        (unique a (faithful (v ∘∙_) conn ∣ a ∘∙ degree m k ∣₂ ∣ zero-map ∣₂
          (cong ∣_∣₂ (sym (∘∙-assoc v a (degree m k)) ∙ cong (_∘∙ degree m k) p)
            ∙ killed ∙ sym (cong ∣_∣₂ (snd (post∘∙ (sphere m) v)))))) })
      (isConnectedSuc→isSurjection conn b)

-- Interchange the two variables of a pointed family. Its two basepoint
-- paths exchange roles, and the coherence square is transposed.
module Pairing (W : Pointed₀) where
  open TodaReversal.Dual W using (Maps; pre; initial; pull)

  swap : {X Y : Pointed₀} → (X →∙ Maps Y) → Y →∙ Maps X
  fst (fst (swap u) y) x = fst (fst u x) y
  snd (fst (swap u) y) i = fst (snd u i) y
  fst (snd (swap u) i) x = snd (fst u x) i
  snd (snd (swap u) i) j = snd (snd u j) i

  -- A family v covering all maps X → [B,W] tests maps into B
  -- whenever the opposite family t detects maps from A.
  module Detect {A B X : Pointed₀} (v : X →∙ Maps B) (t : B →∙ Maps X)
    (hom : isHomogeneous (Maps X))
    (cover : isConnectedFun 2 (fst (post∘∙ X v)))
    (detect : isConnectedFun 2 (fst (post∘∙ A t))) where

    private
      abstract
        natural : (f : A →∙ B) → swap (pre f ∘∙ swap t) ≡ t ∘∙ f
        natural f = →∙Homogeneous≡ hom (funExt λ a → ΣPathP (refl ,
          cong-∙ (λ m → fst m a) (cong (pull f) (snd (swap t))) (initial f)
          ∙ sym (rUnit (snd (fst t (fst f a))))))

    image : ST.∥ A →∙ B ∥₂ → ST.∥ X →∙ Maps A ∥₂
    image x = ST.map (_∘∙ v) (ST.map pre x)

    private
      abstract
        after : (f g : A →∙ B) → image ∣ f ∣₂ ≡ image ∣ g ∣₂ →
          ∣ pre f ∘∙ swap t ∣₂ ≡ ∣ pre g ∘∙ swap t ∣₂
        after f g p = T.rec (ST.squash₂ _ _) (λ { (d , q) →
          cong ∣_∣₂ (cong (pre f ∘∙_) (sym q) ∙ sym (∘∙-assoc (pre f) v d))
          ∙ cong (ST.map (_∘∙ d)) p
          ∙ cong ∣_∣₂ (∘∙-assoc (pre g) v d ∙ cong (pre g ∘∙_) q) })
          (isConnectedSuc→isSurjection cover (swap t))

    abstract
      injective : (x y : ST.∥ A →∙ B ∥₂) → image x ≡ image y → x ≡ y
      injective = ST.elim2 (λ x y → isProp→isSet (unique x y)) λ f g p →
        faithful (t ∘∙_) detect ∣ f ∣₂ ∣ g ∣₂
          (cong ∣_∣₂ (sym (natural f)) ∙ cong (ST.map swap) (after f g p)
            ∙ cong ∣_∣₂ (natural g))
        where
        unique : (x y : ST.∥ A →∙ B ∥₂) → isProp (image x ≡ image y → x ≡ y)
        unique x y p q = funExt λ _ → ST.squash₂ x y _ _

      zero-image : isHomogeneous (Maps A) →
        image ∣ const∙ A B ∣₂ ≡ ∣ const∙ X (Maps A) ∣₂
      zero-image h = cong ∣_∣₂ (→∙Homogeneous≡ h
        (funExt λ x → snd (post∘∙ A (fst v x))))

      nonzero : isHomogeneous (Maps A) → (f : A →∙ B) → ¬ ∣ f ∣₂ ≡ ∣ const∙ A B ∣₂ →
        ¬ ∣ pre f ∘∙ v ∣₂ ≡ ∣ const∙ X (Maps A) ∣₂
      nonzero h f nz p = nz (injective ∣ f ∣₂ ∣ const∙ A B ∣₂ (p ∙ sym (zero-image h)))

  module Zero (X A : Pointed₀) where
    module E = TodaReversal.Exchange X A W
    open import HigherStems.TodaNullVariation using (module Adjunct)
    open import Cubical.Foundations.GroupoidLaws using (rCancel)

    abstract
      exchange-zero : E.transpose (const∙ _ _) ≡ const∙ _ _
      exchange-zero = →∙Homogeneous≡ (TodaReversal.Dual.homogeneous W A)
        (funExt λ x → cong (λ p → Adjunct.map A W (sym p)) (rCancel (refl ∙ refl))
          ∙ Adjunct.unit A W)
