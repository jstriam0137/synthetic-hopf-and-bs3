{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RimMixedGap where

-- The mixed class on the degree-seven and degree-ten axes is
-- nonzero. Its first factor vanishes on the loop-space fibre.
-- It therefore gives a relative generator in degree 17, forcing
-- the preceding cohomology group of the fibre to vanish.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels

private module MixedCupEvaluation where
  -- Realize the mixed class with coefficients A and ℤ by evaluating
  -- the adjunction EM(A,r) ≃ Map*(Sᵈ, EM(A,d+r)). The pointed mapping
  -- space has the right truncation level to extend over K(ℤ,d).
  open import Cubical.Foundations.Isomorphism using (isoFunInjective)
  open import Cubical.Foundations.Univalence using (pathToEquiv)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  import Cubical.HITs.Truncation as T
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isOfHLevel↑∙; isHomogeneousEM)
  open import Cubical.ZCohomology.Base using (coHomK)
  import OddJames

  module At (A : AbGroup ℓ-zero) (m n : ℕ) where
    d = suc m
    r = suc n
    X = EM A r
    Z = EM∙ A (d + r)
    R = S₊∙ d →∙ Z
    private
      e : X ≃ R
      e = pathToEquiv (sym (OddJames.On.sphere A d r))

      point : X
      point = invEq e (const∙ _ _)
    private
      C : Pointed₀
      C = X , point
      level : isOfHLevel (2 + d) (C →∙ Z)
      level = subst (λ D → isOfHLevel (2 + d) (D →∙ Z)) (isHomogeneousEM r point)
        (subst (λ k → isOfHLevel (2 + d) (EM∙ A r →∙ EM∙ A k)) (sym (+-suc d n))
          (isOfHLevel↑∙ d n))

      value : S₊ d → C →∙ Z
      value t = (λ x → fst (fst e x) t) , cong (λ g → fst g t) (secEq e (const∙ _ _))

    abstract
      origin : X
      origin = point

      cup : X → coHomK d → typ Z
      cup x y = fst (T.rec level value y) x

      zero : (y : coHomK d) → cup origin y ≡ pt Z
      zero y = snd (T.rec level value y)

      detect : (g : S₊ d → S₊ d) → isEquiv (λ (f : S₊ d → typ Z) → f ∘ g) →
        (x y : X) → ((t : S₊ d) → cup x T.∣ g t ∣ₕ ≡ cup y T.∣ g t ∣ₕ) → x ≡ y
      detect g aut x y p = isoFunInjective (equivToIso e) x y
        (→∙Homogeneous≡ (isHomogeneousEM (d + r))
          (isoFunInjective (equivToIso (_ , aut)) (fst (fst e x)) (fst (fst e y)) (funExt p)))

private module TernaryRelativeGap where
  -- Suppose the absolute and relative groups in degree n+1 are lines.
  -- A single relative class with nonzero absolute image then forces
  -- the degree-n restriction to be onto, for all ternary coefficients.
  open import Cubical.Foundations.Path using (Square→compPath)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Functions.Surjection using (isSurjection)
  open import Cubical.HITs.Pushout using (inl; inr; push; cofib)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1)
  open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-extension)
  open import TernaryCohomology

  module At {X Y : Type₀} (f : X → Y) (n : ℕ) where
    q : Y → cofib f
    q = inr

    private
      abstract
        close : {Z : Type₀} {z : Z} (u v w : z ≡ z) → Square w refl u v → u ∙ sym v ≡ w
        close u v w p = cong (_∙ sym v) (rUnit u ∙ Square→compPath p) ∙ sym (assoc w v (sym v))
          ∙ cong (w ∙_) (rCancel v) ∙ sym (rUnit w)

        onto : Bij q (suc n) → (A : Ab) → Small A → isSurjection (pull {n = n} {A} f)
        onto b A a = S.elim (λ _ → isProp→isSet T.squash₁) go
          where
          go : (g : X → EM A n) → T.∥ fiber (pull {n = n} {A} f) S.∣ g ∣₂ ∥₁
          go g = T.map test (Iso.fun S.PathIdTrunc₀Iso
            (isoFunInjective (equivToIso (_ , b A a)) S.∣ w ∣₂ S.∣ (λ _ → z) ∣₂ refl))
            where
            e : EM A n ≃ (pt (EM∙ A (suc n)) ≡ pt (EM∙ A (suc n)))
            e = EM≃ΩEM+1 {G = A} n
            z : EM A (suc n)
            z = pt (EM∙ A (suc n))
            w : cofib f → EM A (suc n)
            w = cofiber-extension f z (λ _ → z) (fst e ∘ g)
            test : w ≡ (λ _ → z) → fiber (pull {n = n} {A} f) S.∣ g ∣₂
            test p = S.∣ (λ y → invEq e (u ∙ sym (v y))) ∣₂ ,
              cong S.∣_∣₂ (funExt λ x → cong (invEq e)
                (close u (v (f x)) (fst e (g x)) (λ i j → p i (push x j))) ∙ retEq e (g x))
              where
              u : z ≡ z
              u i = p i (inl tt)
              v : Y → z ≡ z
              v y i = p i (inr y)

    abstract
      gap : Quiet Y n → Line Y (suc n) → Line (cofib f) (suc n) →
        (u v : Y → EM C (suc n)) → ¬ (S.∣ u ∣₂ ≡ S.∣ v ∣₂) →
        S.∣ u ∘ f ∣₂ ≡ S.∣ (λ _ → pt (EM∙ C (suc n))) ∣₂ →
        S.∣ v ∘ f ∣₂ ≡ S.∣ (λ _ → pt (EM∙ C (suc n))) ∣₂ → Quiet X n
      gap small y z u v diff a b A k = T.rec2 isPropIsContr check
        (Iso.fun S.PathIdTrunc₀Iso a) (Iso.fun S.PathIdTrunc₀Iso b)
        where
        zero : EM C (suc n)
        zero = pt (EM∙ C (suc n))
        check : u ∘ f ≡ (λ _ → zero) → v ∘ f ≡ (λ _ → zero) → isContr (H X n A)
        check p r = let
          l = cofiber-extension f zero u (λ x → sym (funExt⁻ p x))
          m = cofiber-extension f zero v (λ x → sym (funExt⁻ r x))
          b = Test.enough q y z S.∣ l ∣₂ S.∣ m ∣₂ diff
          in pull {n = n} {A} f (fst (small A k)) , λ x → T.rec (S.squash₂ _ _)
            (λ { (t , h) → cong (pull {n = n} {A} f) (snd (small A k) t) ∙ h }) (onto b A k x)

open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.ZCohomology.Base using (coHomK)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import TernaryCohomology
open import TernarySuspension using (sphere)

private
  U = S₊ 7
  V = S₊ 10
  K = coHomK 10
  module M = MixedCupEvaluation.At C 9 6
  letter : V → K
  letter = Tr.∣_∣ₕ

module At (three : Small C) {F : Type₀} (a : U → F) (b : V → F)
  (ca : isConnectedFun 10 a)
  (cb : isConnectedFun 13 (λ t → P.inr {f = λ _ → tt} {g = a} (b t)))
  (e : S₊∙ 10 →∙ S₊∙ 10)
  (aut : isEquiv (λ (f : V → EM C 17) → f ∘ fst e))
  (m : U → V → F) (l : (x : U) → m x north ≡ a x)
  (r : (y : V) → m north y ≡ b (fst e y)) where
  private
    u : V → P.cofib a
    u t = P.inr (b t)
    first = elim.isIsoPrecompose a 9 (λ _ → EM C 7 , hLevelEM C 7) (isConnectedFunSubtr 9 1 _ ca)
    second = elim.isIsoPrecompose u 12 (λ _ → K , Tr.isOfHLevelTrunc 12) (isConnectedFunSubtr 12 1 _ cb)
    t : P.cofib a → K
    t = Iso.inv second letter
    y : F → K
    y = t ∘ P.inr
    axes : U × V → F
    axes z = m (fst z) (snd z)
    vertical : U × V → K
    vertical z = letter (fst e (snd z))

    abstract
      vertical-law : T.∥ y ∘ axes ≡ vertical ∥₁
      vertical-law = Tr.rec T.squash₁ (λ p → Tr.rec T.squash₁ (finish p)
        (fst (isConnectedPath 1 (isConnectedPath 2 conn _ _) (left p north) (right north))))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 9 (isConnectedKn 9)) _ _))
        where
        conn : isConnected 3 K
        conn = isConnectedSubtr 3 8 (isConnectedKn 9)
        left : t (P.inl tt) ≡ 0ₖ 10 → (x : U) → y (m x north) ≡ letter (fst e north)
        left p x = cong y (l x) ∙ cong t (sym (P.push x)) ∙ p ∙ cong letter (sym (snd e))
        right : (v : V) → y (m north v) ≡ letter (fst e v)
        right v = cong y (r v) ∙ funExt⁻ (Iso.sec second letter) (fst e v)
        incl : S₊∙ 7 ⋁ S₊∙ 10 → U × V
        incl = ⋁↪ {A = S₊∙ 7} {B = S₊∙ 10}
        connected : isConnectedFun 17 incl
        connected = isConnected⋁↪ {A = S₊∙ 7} {B = S₊∙ 10} {n = 6} {m = 9}
          (sphereConnected 7) (sphereConnected 10)
        finish : (p : t (P.inl tt) ≡ 0ₖ 10) → left p north ≡ right north →
          T.∥ y ∘ axes ≡ vertical ∥₁
        finish p h = T.∣ isoFunInjective
          (elim.isIsoPrecompose incl 17 (λ _ → K , isOfHLevelPlus 5 (Tr.isOfHLevelTrunc 12)) connected)
          (y ∘ axes) vertical
          (funExt λ { (P.inl z) → left p z ; (P.inr z) → right z ; (P.push tt i) → h i }) ∣₁

    module Row (g : U → EM C 7) where
      x : F → EM C 7
      x = Iso.inv first g
      value : F → EM C 17
      value z = M.cup (x z) (y z)

      abstract
        horizontal : (s : U) (v : V) → x (m s v) ≡ g s
        horizontal s v = cong (Tr.rec (hLevelEM C 7) (x ∘ m s))
          (isContr→isProp (isConnectedSubtr 9 2 (sphereConnected 10)) Tr.∣ v ∣ₕ Tr.∣ north ∣ₕ)
          ∙ cong x (l s) ∙ funExt⁻ (Iso.sec first g) s

        vanish : {X : Type₀} (j : X → F) → Quiet X 7 →
          S.∣ value ∘ j ∣₂ ≡ S.∣ (λ _ → pt M.Z) ∣₂
        vanish {X} j small = cong (S.map (λ (f : X → EM C 7) z → M.cup (f z) (y (j z))))
          (isContr→isProp (small C three) S.∣ x ∘ j ∣₂ S.∣ (λ _ → M.origin) ∣₂)
          ∙ cong S.∣_∣₂ (funExt λ z → M.zero (y (j z)))

  module Given {X Y : Type₀} (j : X → Y) (ρ : Y ≃ F) (small : Quiet X 7)
    (previous : Quiet Y 16) (abs : Line Y 17) (rel : Line (P.cofib j) 17) where
    private
      val : (U → EM C 7) → Y → EM C 17
      val g = Row.value g ∘ fst ρ
      abstract
        axis : (k : U → EM C 7) → y ∘ axes ≡ vertical → (s : U) (v : V) →
          val k (invEq ρ (m s v)) ≡ M.cup (k s) (letter (fst e v))
        axis k h s v = cong (Row.value k) (secEq ρ (m s v)) ∙
          cong₂ M.cup (Row.horizontal k s v) (funExt⁻ h (s , v))

        distinct : (f g : U → EM C 7) → val f ≡ val g → y ∘ axes ≡ vertical → f ≡ g
        distinct f g w h = funExt λ s → M.detect (fst e) aut (f s) (g s) λ v →
          sym (axis f h s v) ∙ funExt⁻ w (invEq ρ (m s v)) ∙ axis g h s v

        faithful : (f g : U → EM C 7) → S.∣ val f ∣₂ ≡ S.∣ val g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
        faithful f g p = T.rec2 (S.squash₂ _ _) (λ w h → cong S.∣_∣₂ (distinct f g w h))
          (Iso.fun S.PathIdTrunc₀Iso p) vertical-law

    abstract
      gap : Quiet X 16
      gap A k = S.elim2 {C = λ x y → ¬ (x ≡ y) → isContr (H X 16 A)}
        (λ _ _ → isProp→isSet (isPropΠ λ _ → isPropIsContr))
        (λ f g neq → TernaryRelativeGap.At.gap j 16 previous abs rel (val f) (val g)
          (λ e → neq (faithful f g e)) (Row.vanish f (fst ρ ∘ j) small)
          (Row.vanish g (fst ρ ∘ j) small) A k)
        (fst r₇ fone) (fst r₇ fzero)
        (λ p → snotz (cong fst (isoFunInjective (equivToIso r₇) _ _ p)))
        where
        r₇ : fst C ≃ H U 7 C
        r₇ = read (sphere 6) C three
