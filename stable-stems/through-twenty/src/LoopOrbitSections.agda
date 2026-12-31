{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopOrbitSections where

-- Loop sections over a base approximated by a 4-sphere.
-- The symmetry argument needs only that two acts invertibly.

module SymmetricOrbit where

  -- Let an abelian loop space act on a commutative loop space by
  -- transport. The second difference along a 3-sphere is symmetric,
  -- so the twist on S³ ∧ S³ kills it when two is invertible. Thus
  -- its first difference is itself invariant under transport.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Transport using (substComposite)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.Foundations.Path using (compPathl-cancel)
  open import Cubical.Data.Nat using (isSetℕ; +-comm)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; invSphere)
  open import Cubical.HITs.Sn.Multiplication using (_⌣S_; -S^; -S^·2; comm⌣S)
  open import Cubical.Homotopy.Loopspace using (Ω; isComm∙)
  import ReducedCupFactors
  import ModTwoSphereSwap

  A = S₊ 3
  o = ptSn 3

  Halves : Pointed₀ → Type₀
  Halves X = (x : typ (Ω X)) → x ∙ x ≡ refl → x ≡ refl

  private
    abstract
      twist : (x y : A) → y ⌣S x ≡ invSphere (x ⌣S y)
      twist x y = comm⌣S y x
        ∙ cong (λ p → subst S₊ p (-S^ 9 (x ⌣S y))) (isSetℕ 6 6 (+-comm 3 3) refl)
        ∙ transportRefl _ ∙ cong invSphere (-S^·2 4 (x ⌣S y))

  abstract
    symmetric : (X : Pointed₀) → Halves X → (f : A → A → typ (Ω X)) →
      ((x y : A) → f x y ≡ f y x) → ((y : A) → f o y ≡ refl) → (x y : A) → f x y ≡ refl
    symmetric X half f flip left x y = half (f x y) (cong (_∙ f x y)
      (flip x y ∙ sym (snd p y x) ∙ cong (fst p) (twist x y)
        ∙ ModTwoSphereSwap.Invert.reflects 4 X (fst p) (snd p o o ∙ left o) (x ⌣S y)
        ∙ cong sym (snd p x y)) ∙ lCancel _)
      where
      p : Σ[ g ∈ (S₊ 6 → typ (Ω X)) ] ((x y : A) → g (x ⌣S y) ≡ f x y)
      p = ReducedCupFactors.For.factor (pt X) 3 3 f left (λ a → flip a o ∙ left a)

  module At {B : Type₀} (P : B → Pointed₀) (b : B)
      (commute : isComm∙ (B , b)) (commutes : isComm∙ (P b))
      (half : Halves (P b)) (a : S₊∙ 3 →∙ Ω (B , b)) where
    R : B → Type₀
    R x = typ (Ω (P x))
    U : B → Type₀
    U x = S₊∙ 3 →∙ Ω (P x)

    private
      act : (b ≡ b) → R b → R b
      act p = subst R p

      abstract
        preserves : {t : B} (p : b ≡ t) (u v : R b) →
          subst R p (sym u ∙ v) ≡ sym (subst R p u) ∙ subst R p v
        preserves p u v = J (λ t p → subst R p (sym u ∙ v) ≡ sym (subst R p u) ∙ subst R p v)
          (substRefl {B = R} _ ∙ sym (cong₂ _∙_ (cong sym (substRefl {B = R} _)) (substRefl {B = R} _))) p

        transport-map : {t : B} (p : b ≡ t) (f : U b) (x : A) →
          fst (subst U p f) x ≡ subst R p (fst f x)
        transport-map p f x = J (λ t p → fst (subst U p f) x ≡ subst R p (fst f x))
          (cong (λ (w : U b) → fst w x) (substRefl {B = U} f) ∙ sym (substRefl {B = R} _)) p

    module Difference (z : R b) where
      g : A → R b
      g x = act (fst a x) z
      origin : g o ≡ z
      origin = cong (λ p → act p z) (snd a) ∙ substRefl {B = R} _
      h : U b
      fst h x = sym z ∙ g x
      snd h = cong (sym z ∙_) origin ∙ lCancel _

      private
        pair : A → A → R b
        pair x y = act (fst a x) (g y)
        cross : A → A → R b
        cross x y = sym (fst h x ∙ fst h y) ∙ (sym z ∙ pair x y)

        abstract
          swap : (x y : A) → pair x y ≡ pair y x
          swap x y = sym (substComposite R (fst a y) (fst a x) z)
            ∙ cong (λ p → act p z) (commute _ _) ∙ substComposite R (fst a x) (fst a y) z

          flip : (x y : A) → cross x y ≡ cross y x
          flip x y = cong₂ _∙_ (cong sym (commutes _ _)) (cong (sym z ∙_) (swap x y))

          left : (y : A) → cross o y ≡ refl
          left y = cong₂ _∙_ (cong sym (cong (_∙ fst h y) (snd h) ∙ sym (lUnit _)))
            (cong (sym z ∙_) (cong (λ p → act p (g y)) (snd a) ∙ substRefl {B = R} _)) ∙ lCancel _

          linear : (x y : A) → sym z ∙ pair x y ≡ fst h x ∙ fst h y
          linear x y = sym (compPathl-cancel (fst h x ∙ fst h y) _)
            ∙ cong ((fst h x ∙ fst h y) ∙_) (symmetric (P b) half cross flip left x y)
            ∙ sym (rUnit _)

      abstract
        invariant : (x : A) → subst U (fst a x) h ≡ h
        invariant x = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y →
          transport-map (fst a x) h y ∙ preserves (fst a x) z (g y)
          ∙ cong (sym (g x) ∙_) (sym (compPathl-cancel z _) ∙ cong (z ∙_) (linear x y)
            ∙ assoc z (fst h x) (fst h y) ∙ cong (_∙ fst h y) (compPathl-cancel z _))
          ∙ compPathl-cancel (sym (g x)) _)

module Family where

  -- Commutation and cancellation of doubling for sections of a
  -- loop family. Invertibility propagates from any one fibre.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
  import Cubical.HITs.Truncation as T
  open import Cubical.Homotopy.Loopspace using (Ω; EH; isComm∙)
  open import Cubical.Homotopy.Connected
  open SymmetricOrbit using (Halves)
  import LoopMultiple

  Double : Pointed₀ → Type
  Double X = isEquiv (fst (LoopMultiple.On.pow X 2))

  module At {B : Pointed₀} (c : isConnected 2 (typ B)) (P : typ B → Pointed₀) where
    S : Pointed₀
    S = ((x : typ B) → typ (Ω (P x))) , (λ _ → refl)

    private
      at : (x : typ B) → typ S → typ (Ω (P x))
      at x f = f x

    abstract
      comm : isComm∙ S
      comm p q i j x = (cong-∙ (at x) p q
        ∙ EH {A = P x} 0 (cong (at x) p) (cong (at x) q)
        ∙ sym (cong-∙ (at x) q p)) i j

      half : Double (Ω (P (pt B))) → Halves S
      half h p a i j x = proof x i j
        where
        here : (x : typ B) → Double (Ω (P x))
        here x = T.rec (isPropIsEquiv _) (λ r → subst (λ y → Double (Ω (P y))) r h)
          (fst (isConnectedPath 1 c (pt B) x))

        proof : (x : typ B) → cong (at x) p ≡ refl
        proof x = sym (retEq e r) ∙ cong (invEq e)
          (cong (r ∙_) (sym (rUnit r)) ∙ sym (cong-∙ (at x) p p) ∙ cong (cong (at x)) a
            ∙ sym (snd pow)) ∙ retEq e _
          where
          r : typ (Ω (Ω (P x)))
          r = cong (at x) p
          pow : Ω (Ω (P x)) →∙ Ω (Ω (P x))
          pow = LoopMultiple.On.pow (Ω (P x)) 2
          e : typ (Ω (Ω (P x))) ≃ typ (Ω (Ω (P x)))
          e = fst pow , here x

-- For a loop family over a base approximated by S⁴, a choice in
-- the bottom fibre extends exactly when its orbit along S³ is
-- null. The symmetric orbit lemma constructs the nullhomotopy
-- from connectivity of the third loop space of sections.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω; isComm∙)
open import Cubical.Homotopy.Connected using (isConnectedFun; module elim)
open import ColumnShift using (Connected)
open SymmetricOrbit using (A; o; Halves; module At)

module Along {B : Type₀} (u : S₊ 4 → B) (conn : isConnectedFun 8 u) where
  b = u north
  mer : (x : A) → b ≡ u south
  mer x = cong u (merid x)
  axis : S₊∙ 3 →∙ Ω (B , b)
  axis = (λ x → mer x ∙ sym (mer o)) , rCancel _

  module Extend (P : B → Type₀) (h : (x : B) → isOfHLevel 8 (P x))
      (z : P b) (invariant : (x : A) → subst P (fst axis x) z ≡ z) where
    private
      abstract
        edge : (x : A) → subst P (mer x) z ≡ subst P (mer o) z
        edge x = sym (substRefl {B = P} _)
          ∙ cong (λ p → subst P p (subst P (mer x) z)) (sym (lCancel (mer o)))
          ∙ substComposite P (sym (mer o)) (mer o) (subst P (mer x) z)
          ∙ cong (subst P (mer o)) (sym (substComposite P (mer x) (sym (mer o)) z)
            ∙ invariant x)

      s : (x : S₊ 4) → P (u x)
      s north = z
      s south = subst P (mer o) z
      s (merid a i) = toPathP (edge a) i
      e = elim.isIsoPrecompose u 8 (λ x → P x , h x) conn

    section : Σ[ t ∈ ((x : B) → P x) ] t b ≡ z
    section = Iso.inv e s , funExt⁻ (Iso.sec e s) north

  module Loops (P : B → Pointed₀) (c : isComm∙ (B , b))
      (d : isComm∙ (P b)) (half : Halves (P b)) where
    private module M = At P b c d half axis
    open M using (R; U)
    All : Pointed₀
    All = ((x : B) → R x) , λ _ → refl
    module With (h : (x : B) → isOfHLevel 8 (R x)) (e : Connected (typ All))
        (f : Connected (S₊∙ 3 →∙ All)) where
      private
        level : (x : B) → isOfHLevel 8 (U x)
        level x = isOfHLevelΣ 8 (isOfHLevelΠ 8 (λ _ → h x)) (λ _ → isOfHLevelPath 8 (h x) _ _)
        pack : ((x : B) → U x) → S₊∙ 3 →∙ All
        fst (pack g) a x = fst (g x) a
        snd (pack g) i x = snd (g x) i

        abstract
          orbit : (z : R b) → T.∥ ((x : A) → subst R (fst axis x) z ≡ z) ∥₁
          orbit z = T.map (λ p x → sym (compPathl-cancel z _)
            ∙ cong (z ∙_) (sym (cong (λ w → fst w x) (snd step))
              ∙ cong (λ w → fst w x b) p) ∙ sym (rUnit _))
            (Iso.fun S.PathIdTrunc₀Iso
              (isContr→isProp f S.∣ pack (fst step) ∣₂ S.∣ const∙ _ _ ∣₂))
            where
            module D = M.Difference z
            step : Σ[ t ∈ ((x : B) → U x) ] t b ≡ D.h
            step = Extend.section U level D.h D.invariant

      abstract
        connected : Connected (R b)
        connected = S.∣ refl ∣₂ , S.elim (λ _ → isProp→isSet (S.squash₂ _ _))
          λ z → T.rec (S.squash₂ _ _) (λ w →
            let t , q = Extend.section R h z w in
            cong (S.map (λ (g : typ All) → g b)) (isContr→isProp e S.∣ pt All ∣₂ S.∣ t ∣₂)
              ∙ cong S.∣_∣₂ q) (orbit z)
