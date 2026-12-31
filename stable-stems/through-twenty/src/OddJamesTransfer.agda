{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddJamesTransfer where

-- The fibre of the commutator splitting is sufficiently connected
-- for odd-primary transfer in all the positive stems. On the first
-- axis the comparison is just inclusion of a one-letter word.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import JamesCommutator

private module OddJamesSplitting where
  -- The commutator splitting is a cohomology equivalence for all
  -- coefficients on which 2 is invertible. No truncation of mapping
  -- spaces is taken, and the comparison holds in every degree.

  open import Cubical.Foundations.Equiv
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import FibreCohomology using (pull)
  import JamesSwapDifference

  private module JamesDoubleComparison where
    -- Comparing a map f with f after the commutator splitting.
    -- The only loss in taking two successive differences is a factor 2.
    open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; isoToIsEquiv)
    open import Cubical.Foundations.Pointed.Homogeneous using
      (isHomogeneousPath; →∙Homogeneous≡; →∙HomogeneousPathP)
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel)
    open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
    open import Cubical.Data.Sigma using (_×_; ≡-×)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    open import Cubical.HITs.Sn.Multiplication using (_⌣S_; IdR⌣S; IdL⌣S)
    import Cubical.HITs.James.Base as J
    open import Cubical.Data.Sigma using (≃-×; Σ-assoc-≃)
    import JamesDifference
    import ReducedCupFactors

    module On (l : ℕ) (Z : Pointed₀) where
      open JamesCommutator.On l
      private module U = JamesDifference.On X Z
      private module T = JamesDifference.On B Z
      private module R = ReducedCupFactors.For (pt Z)
      pair× : {A B : Type₀} → A → B → A × B
      pair× a b = a , b
      Y = typ (Ω Z)
      F = X →∙ Ω Z
      D = B →∙ Ω Z

      cut : (A × V → Y) → (V → Y) × (V → F)
      fst (cut h) w = h (o , w)
      fst (snd (cut h) w) x = h (x , w) ∙ sym (h (o , w))
      snd (snd (cut h) w) = rCancel _

      assemble : (V → Y) × (V → F) → A × V → Y
      assemble (h , g) (x , w) = fst (g w) x ∙ h w

      private
        homogeneous = isHomogeneousPath (typ Z) {x = pt Z} refl

      abstract
        cut-good : isEquiv cut
        cut-good = isoToIsEquiv (iso cut assemble
          (λ (h , g) → ≡-× (funExt λ w → cong (_∙ h w) (snd (g w)) ∙ sym (lUnit _))
            (funExt λ w → →∙Homogeneous≡ homogeneous (funExt λ x →
              cong (λ z → (fst (g w) x ∙ h w) ∙ sym z)
                (cong (_∙ h w) (snd (g w)) ∙ sym (lUnit _))
              ∙ compPathr-cancel (sym (h w)) (fst (g w) x))))
          (λ h → funExt λ (x , w) → compPathr-cancel (h (o , w)) (h (x , w))))

      module Pair (g : A × V → F) (w : V) where
        raw : A → A → Y
        raw x y = fst (g (y , w)) x ∙ sym (fst (g (o , w)) x)
        mix : A → A → Y
        mix x y = raw x y ∙ raw x y
        sq = λ (a : Y) → a ∙ a
        left : (y : A) → mix o y ≡ refl
        left y = cong sq (cong₂ _∙_ (snd (g (y , w))) (cong sym (snd (g (o , w)))) ∙ rCancel refl) ∙ rCancel refl
        right : (x : A) → mix x o ≡ refl
        right x = cong sq (rCancel _) ∙ rCancel refl
        result = R.factor d d mix left right

      separate : (A × V → F) → (V → D) × (V → F)
      fst (fst (separate g) w) = fst (Pair.result g w)
      snd (fst (separate g) w) = snd (Pair.result g w) o o ∙ Pair.left g w o
      snd (separate g) w = g (o , w)

      module With (twice : isEquiv (λ (a : Y) → a ∙ a)) where
        double : Y ≃ Y
        double = _ , twice
        half = invEq double
        zero : half refl ≡ refl
        zero = cong half (sym (rCancel refl)) ∙ retEq double refl

        together : (V → D) × (V → F) → A × V → F
        fst (together (h , k) (y , w)) x = half (fst (h w) (x ⌣S y)) ∙ fst (k w) x
        snd (together (h , k) (y , w)) = cong₂ _∙_ (cong half (snd (h w)) ∙ zero) (snd (k w)) ∙ rCancel refl

        abstract
          axis : (h : V → D) (k : V → F) (w : V) (x : A) →
            fst (together (h , k) (o , w)) x ≡ fst (k w) x
          axis h k w x = cong (_∙ fst (k w) x)
            (cong (λ z → half (fst (h w) z)) (IdL⌣S {n = d} {m = d} x) ∙ cong half (snd (h w)) ∙ zero)
            ∙ sym (lUnit _)

          second : (h : V → D) (k : V → F) (w : V) (x y : A) →
            fst (fst (separate (together (h , k))) w) (x ⌣S y) ≡ fst (h w) (x ⌣S y)
          second h k w x y = snd (Pair.result (together (h , k)) w) x y
            ∙ cong (fst double) (cong (λ z → (half a ∙ fst (k w) x) ∙ sym z) (axis h k w x)
              ∙ compPathr-cancel (sym (fst (k w) x)) (half a))
            ∙ secEq double a
            where a : Y
                  a = fst (h w) (x ⌣S y)

          separate-good : isEquiv separate
          separate-good = isoToIsEquiv (iso separate together
            (λ (h , k) → ≡-× (funExt λ w → →∙Homogeneous≡ homogeneous
              (funExt (R.ext d d {f = fst (fst (separate (together (h , k))) w)} {g = fst (h w)} (second h k w))))
              (funExt λ w → →∙Homogeneous≡ homogeneous (funExt (axis h k w))))
            (λ g → funExt λ (y , w) → →∙Homogeneous≡ homogeneous (funExt λ x →
              cong (_∙ fst (g (o , w)) x)
                (cong half (snd (Pair.result g w) x y) ∙ retEq double (Pair.raw g w x y))
              ∙ compPathr-cancel (fst (g (o , w)) x) (fst (g (y , w)) x))))

      private
        analyse : (A × V → Y) ≃ (Y × ((V → D) × (V → F)))
        analyse = compEquiv (_ , cut-good) (compEquiv (≃-× (T.read , T.good) (idEquiv _))
          (Σ-assoc-≃ {A = Y} {B = λ _ → V → D} {C = λ _ _ → V → F}))

        module Check (f : W → Y) where
          h = λ (w : V) → f (pairs w)
          g = λ (xw : A × V) → U.diff f (split xw)
          k = λ (w : V) → U.diff f (pairs w)
          abstract
            restrict : cut (λ u → f (split u)) ≡ (h , k)
            restrict = ≡-× (funExt λ w → sym (cong f (J.unit (pairs w))))
              (funExt λ w → →∙Homogeneous≡ homogeneous (funExt λ x →
                cong (λ z → f (x J.∷ pairs w) ∙ sym (f z)) (sym (J.unit (pairs w)))))
            basepoint : k ≡ snd (separate g)
            basepoint = funExt λ w → cong (U.diff f) (J.unit (pairs w))
            mixed : (w : V) (x y : A) → Pair.raw g w x y ≡ JamesSwapDifference.On.For.m l Z f (pairs w) x y
            mixed w x y = cong (λ z → fst (g (y , w)) x ∙ sym (fst (U.diff f z) x)) (sym (J.unit (pairs w)))

          module Abelian (comm : (a b : Y) → a ∙ b ≡ b ∙ a) (i : ℕ) (odd : d · d ≡ suc (i + i)) where
            abstract
              top : (w : V) → T.diff h w ≡ fst (separate g) w
              top w = →∙Homogeneous≡ homogeneous (funExt (R.ext d d
                {f = fst (T.diff h w)} {g = fst (fst (separate g) w)}
                λ x y → JamesSwapDifference.On.For.Abelian.change l Z f (pairs w) comm i odd x y
                  ∙ sym (snd (Pair.result g w) x y ∙ cong (Pair.sq g w) (mixed w x y))))
              square : fst analyse (λ u → f (split u)) ≡ (f J.[] , separate g)
              square = cong (λ z → pair× (fst (T.read (fst z))) (pair× (snd (T.read (fst z))) (snd z))) restrict
                ∙ ≡-× refl (≡-× (funExt top) basepoint)

      abstract
        step : ((a b : Y) → a ∙ b ≡ b ∙ a) → (i : ℕ) → d · d ≡ suc (i + i) →
          isEquiv (λ (a : Y) → a ∙ a) → isEquiv (pull split F) → isEquiv (pull split Y)
        step comm i odd twice prev = subst isEquiv (funExt λ f →
          cong (invEq analyse) (sym (Check.Abelian.square f comm i odd))
            ∙ retEq analyse (pull split Y f))
          (snd (compEquiv (U.read , U.good)
            (compEquiv (≃-× (idEquiv Y) (compEquiv (pull split F , prev) (_ , With.separate-good twice)))
              (invEquiv analyse))))

  open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv; isoToPath)
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm; +-comm; +-suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Nat.Order using (_<_; <-wellfounded; splitℕ-<)
  open import Cubical.Data.Sum using (inl; inr)
  open import Cubical.Induction.WellFounded using (module WFI)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.Group.Base using (hLevΩ+; IsoSphereMapΩ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using
    (EM≃ΩEM+1; EM≃ΩEM+1∙; EM→ΩEM+1-hom)
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (commₖ; _+ₖ_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (Inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import PrimeCofibreTransfer using (Comparison)
  open import LoopDetection using (Killed)

  import OddJames
  import WordDiagonal

  module Coefficients (D : AbGroup ℓ-zero) where
    private
      G = AbGroup→Group D
      module G = GroupStr (snd G)
      module M = WordDiagonal.On.M 0 (isConnectedσ 1 {A = S₊∙ 2} (sphereConnected 2)) D

    Twice : Type₀
    Twice = isEquiv (λ x → x G.· x)
    abstract
      odd : (p : ℕ) → Killed p G → Inverse p 2 → Twice
      odd p h (i , t) = isoToIsEquiv (iso _ (pos i ℤ[ G ]·_)
        (λ x → to-ℤ _ ∙ sym (multiply G x 2 i)
          ∙ cong (λ j → pos j ℤ[ G ]· x) (·-comm 2 i) ∙ multiply G x i 2 ∙ t G x (h x))
        (λ x → cong (pos i ℤ[ G ]·_) (to-ℤ x) ∙ t G x (h x)))
        where
        to-ℤ : (x : fst G) → x G.· x ≡ pos 2 ℤ[ G ]· x
        to-ℤ x = cong (x G.·_) (sym (G.·IdR x))

    module Degree (n : ℕ) where
      Z = EM∙ D (suc n)
      Y = typ (Ω Z)
      e = EM≃ΩEM+1 {G = D} n
      abstract
        ab : (a b : Y) → a ∙ b ≡ b ∙ a
        ab a b = cong₂ _∙_ (sym (secEq e a)) (sym (secEq e b))
          ∙ sym (EM→ΩEM+1-hom {G = D} n _ _) ∙ cong (fst e) (commₖ {G = D} n _ _)
          ∙ EM→ΩEM+1-hom {G = D} n _ _ ∙ cong₂ _∙_ (secEq e b) (secEq e a)

        invertible : Twice → isEquiv (λ (a : Y) → a ∙ a)
        invertible h = rCancelIsEquiv (λ a → a ∙ a) (fst e)
          (subst isEquiv (funExt λ x → EM→ΩEM+1-hom {G = D} n x x)
            (snd (compEquiv (M.scale 1 n , M.By.lift 1 n h) e))) (snd e)

  module On (r : ℕ) where
    l = r · 2
    open JamesCommutator.On l

    Good : Type₀ → Type₀
    Good Y = isEquiv (pull split Y)

    module For (D : AbGroup ℓ-zero) (double : Coefficients.Twice D) where
      private
        module C = Coefficients D
        module I = WFI <-wellfounded
        Goal : ℕ → Type₀
        Goal n = Good (EM D n)

        short : (n : ℕ) → n < d → isProp (X →∙ EM∙ D n)
        short n (i , t) = subst isProp (sym (isoToPath (IsoSphereMapΩ d)))
          (hLevΩ+ {A = EM∙ D n} 1 d (subst (λ j → isOfHLevel j (EM D n))
            (+-suc i (suc n) ∙ cong suc t ∙ +-comm 1 d) (isOfHLevelPlus i (hLevelEM D n))))

        reduce : (n : ℕ) → ((k : ℕ) → k < n → Goal k) → Good (X →∙ EM∙ D n)
        reduce n h with splitℕ-< n d
        ... | inl t = isoToIsEquiv (iso _ (λ _ _ → const∙ _ _)
          (λ f → funExt λ w → short n t _ _) (λ f → funExt λ w → short n t _ _))
        ... | inr (k , t) = subst Good
          (sym (OddJames.On.sphere D d k) ∙ cong (λ j → X →∙ EM∙ D j) (+-comm d k ∙ t))
          (h k ((2 + l) , +-suc (2 + l) k ∙ +-comm d k ∙ t))

        step : (n : ℕ) → ((k : ℕ) → k < n → Goal k) → Goal n
        step n h = subst (λ Z → Good (typ Z)) (sym (EM≃ΩEM+1∙ {G = D} n))
          (JamesDoubleComparison.On.step l (C.Degree.Z n) (C.Degree.ab n) (4 + 6 · r + 2 · (r · r))
            (JamesSwapDifference.odd-square r) (C.Degree.invertible n double)
            (subst (λ Z → Good (X →∙ Z)) (EM≃ΩEM+1∙ {G = D} n) (reduce n h)))

      abstract
        comparison : (n : ℕ) → Good (EM D n)
        comparison = I.induction {P = Goal} step

    abstract
      odd : (p : ℕ) → Inverse p 2 → Comparison p split
      odd p u D h = For.comparison D (Coefficients.odd D p h u)

open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (invIso; isoToPath)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (≤-+-≤; suc-≤-suc; zero-≤)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import StemSeven.TorsionTransfer using (Inverse)
open import MultipleLift using (Divides)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as L
import PrimeCofibreTransfer

private
  abstract
    connected : (l : ℕ) → isConnected 4 (J.James (S₊∙ (3 + l)))
    connected l = subst (isConnected 4)
      (isoToPath (equivToIso (JamesCommutator.On.e l)))
      (isConnectedPath 4 (isConnectedSubtr' l 5 (sphereConnected (4 + l))) _ _)

module At (r : ℕ) where
  l = r · 2
  open JamesCommutator.On l
  P = X ×∙ J.James∙ B
  f : P →∙ J.James∙ X
  f = split , sym (J.unit J.[])

  private
    inc : A → typ P
    inc x = x , J.[]
    abstract
      projection : isConnectedFun 4 (λ (z : typ P) → fst z)
      projection x = isConnectedRetractFromIso 4 (invIso (fiberProjIso A (λ _ → V) x)) (connected (l + d))

      axis : isConnectedFun 4 (λ x → split (inc x))
      axis = subst (isConnectedFun 4) (funExt letter)
        (isConnectedComp (fst e) σ 4 (isEquiv→isConnected _ (snd e) 4)
          (isConnectedFun≤ 4 (d + d) σ
            (≤-+-≤ (suc-≤-suc (suc-≤-suc zero-≤)) (suc-≤-suc (suc-≤-suc zero-≤)))
            (isConnectedσ (2 + l) {A = X} (sphereConnected d))))

  abstract
    full : isConnectedFun 4 split
    full = isConnectedFunCancel inc split 3 (isConnectedFunCancel' inc fst 3 projection isConnectedId) axis

    target : isConnected 3 W
    target = isConnectedSubtr 3 1 (connected l)

module On (r p : ℕ) (u : Inverse p 2) where
  open At r public using (f)
  open At r using (l; full; target)
  open JamesCommutator.On l
  abstract
    divide : (t : ℕ) → Divides p (π'∘∙Hom (d + t) f)
    divide t = PrimeCofibreTransfer.On.divide p (l + t) f target (full J.[]) (OddJamesSplitting.On.odd r p u)
