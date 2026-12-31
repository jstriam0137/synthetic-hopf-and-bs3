{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddJamesWhitehead where

-- The entire second axis of the odd James splitting is postcomposition
-- with the Whitehead square. There is no metastable range restriction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.James.Base as J
import JamesCommutator
import Cubical.HITs.PropositionalTruncation as T

private module JamesWhiteheadWords where
  -- Pass from one commutator to an arbitrary James word. The decoding
  -- convention appends a loop on the right, so compare inverse loops
  -- by the difference under one prefix.

  private module JamesWhiteheadLetter where
    -- The commutator of two suspension letters is the adjoint of the
    -- Whitehead square with the library orientation. Cancellation of the
    -- variable conjugating loop uses the reduced diagonal of a suspension.
    open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Transport
    open import Cubical.Foundations.Univalence using (uaβ)
    open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; σ-invSphere; invSphere; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (_⌣S_; IdL⌣S)
    open import Cubical.HITs.Susp using (toSusp; toSuspPointed; Susp∙; merid)
    import Cubical.HITs.James.LoopSuspEquiv as Loop
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr')
    import ReducedCupFactors
    import WhiteheadDifference
    import JamesSwapDifference

    module Read (X : Pointed₀) (c : isConnected 2 (typ X)) where
      private
        code = Loop.Code X c
        e = Loop.ΩΣ≃J X c
        L = typ (Ω (Susp∙ (typ X)))
        o = pt X
      decode = invEq e

      private
        abstract
          code-step : (x : typ X) (w : J.James X) → subst code (merid x) w ≡ x J.∷ w
          code-step x w = uaβ (_ , Loop.isEquiv∷ X c x) w

          prefix : (x : typ X) (w : J.James X) → subst code (toSusp X x) w ≡ x J.∷ w
          prefix x w = substComposite code (merid x) (sym (merid o)) w
            ∙ cong (subst code (sym (merid o)))
              (code-step x w ∙ J.unit (x J.∷ w) ∙ sym (code-step o _))
            ∙ transport⁻Transport (cong code (merid o)) _

      abstract
        initial : decode J.[] ≡ refl
        initial = retEq e refl

        action : (z : L) (w : J.James X) → decode (subst code z w) ≡ decode w ∙ z
        action z w = cong (λ v → decode (subst code z v)) (sym (secEq e w))
          ∙ cong decode (sym (substComposite code (decode w) z J.[])) ∙ retEq e (decode w ∙ z)

        letter : (x : typ X) (w : J.James X) → decode (x J.∷ w) ≡ decode w ∙ toSusp X x
        letter x w = cong decode (sym (prefix x w)) ∙ action (toSusp X x) w

      translate : (z : L) (w : J.James X) → decode (subst code z w) ≡
        decode w ∙ decode (subst code z J.[])
      translate z w = action z w ∙ cong (decode w ∙_) (sym (retEq e z))

    private
      module _ {X : Type₀} {a : X} where
        Paths = a ≡ a

        abstract
          cancel-left : (p q r : Paths) → p ∙ q ≡ p ∙ r → q ≡ r
          cancel-left p q r e = sym (compPathl-cancel (sym p) q)
            ∙ cong (sym p ∙_) e ∙ compPathl-cancel (sym p) r

          reverse : (u v t : Paths) → t ∙ v ∙ sym u ≡ sym u ∙ v →
            v ∙ t ≡ t ∙ v → (u ∙ v) ∙ t ≡ v ∙ u
          reverse u v t e p = sym (assoc u v t) ∙ cong (u ∙_) p
            ∙ sym (compPathr-cancel u (u ∙ t ∙ v))
            ∙ cong (_∙ u) (sym (assoc u (t ∙ v) (sym u))
              ∙ cong (u ∙_) (sym (assoc t v (sym u)) ∙ e) ∙ compPathl-cancel u v)

          commute : (m n : Paths) → (m ∙ n) ∙ sym (n ∙ m) ≡ refl → m ∙ n ≡ n ∙ m
          commute m n h = sym (compPathr-cancel (n ∙ m) (m ∙ n))
            ∙ cong (_∙ n ∙ m) h ∙ sym (lUnit _)

    module On (l : ℕ) where
      open JamesCommutator.On l
      module D = Read X c
      module H = WhiteheadDifference.At (2 + l)
      private
        module R = ReducedCupFactors.For (pt H.Y)
        τ = fst H.w

        module At (x : A) where
          y : A → L
          y z = τ (x ⌣S z)
          raw : A → A → L
          raw u v = (σ u ∙ y v) ∙ sym (y v ∙ σ u)
          private
            abstract
              first : (v : A) → raw o v ≡ refl
              first v = cong₂ _∙_
                (cong (_∙ y v) (snd (toSuspPointed X)) ∙ sym (lUnit _))
                (cong sym (cong (y v ∙_) (snd (toSuspPointed X)) ∙ sym (rUnit _)))
                ∙ rCancel _

              second : (u : A) → raw u o ≡ refl
              second u =
                let t = cong τ (IdL⌣S {n = d} {m = d} x) ∙ snd H.w
                in cong₂ _∙_
                  (cong (σ u ∙_) t ∙ sym (rUnit _))
                  (cong sym (cong (_∙ σ u) t ∙ sym (lUnit _)))
                  ∙ rCancel _

            f = R.factor d d raw first second

          abstract
            central : (v : A) → σ v ∙ y v ≡ y v ∙ σ v
            central v = commute _ _ (sym (snd f v v)
              ∙ cong (fst f) (JamesSwapDifference.On.diagonal l H.Y v
                ∙ sym (JamesSwapDifference.On.diagonal l H.Y o))
              ∙ snd f o o ∙ first o)

        abstract
          loop : T.∥ H.c ≡ refl ∥₁
          loop = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 (isConnectedPath 2
            (isConnectedSubtr' (2 + l) 3 (sphereConnected (suc d))) (pt H.Y) (pt H.Y)) H.c refl))

          word : (t : H.c ≡ refl) (x y : A) →
            (σ x ∙ σ y) ∙ τ (x ⌣S y) ≡ σ y ∙ σ x
          word t x y = reverse (σ x) (σ y) a
            (cong (a ∙_) (lUnit _ ∙ cong₂ _∙_ (sym t) (cong (σ y ∙_) (sym z)))
              ∙ H.difference x y ∙ cong₂ _∙_ t (cong (_∙ σ y) z) ∙ sym (lUnit _))
            (At.central x y)
            where
            a : L
            a = τ (x ⌣S y)
            z : σ (invSphere x) ≡ sym (σ x)
            z = σ-invSphere (2 + l) x

          two : (x y : A) → D.decode (y J.∷ (x J.∷ J.[])) ≡ σ x ∙ σ y
          two x y = D.letter y _ ∙ cong (_∙ σ y)
            (D.letter x J.[] ∙ cong (_∙ σ x) D.initial ∙ sym (lUnit _))

      δ : typ B → L
      δ z = D.decode (act z J.[])

      abstract
        shift : (z : typ B) (w : W) → D.decode (act z w) ≡ D.decode w ∙ δ z
        shift z w = D.translate _ w

        commute-letter : (x y : A) → (σ x ∙ σ y) ∙ δ (x ⌣S y) ≡ σ y ∙ σ x
        commute-letter x y = cong (_∙ δ (x ⌣S y)) (sym (two x y))
          ∙ sym (shift (x ⌣S y) (y J.∷ (x J.∷ J.[])))
          ∙ cong D.decode (interchange x y J.[]) ∙ two y x

        single : T.∥ ((z : typ B) → δ z ≡ fst H.w z) ∥₁
        single = T.map (λ t → R.ext d d {f = δ} {g = τ} λ x y →
          cancel-left (σ x ∙ σ y) _ _ (commute-letter x y ∙ sym (word t x y))) loop

  open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
  open import Cubical.Foundations.GroupoidLaws using (symDistr; rUnit)
  open import Cubical.Foundations.Path using (compPathr-cancel)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr')

  import JamesDifference

  module Read (B Y : Pointed₀) (w : typ B → typ (Ω Y)) where
    private
      module D = JamesDifference.On B Y
      e : (J.James B → typ (Ω Y)) ≃ D.D
      e = D.read , D.good

    Step : (J.James B → typ (Ω Y)) → Type₀
    Step f = (z : typ B) (v : J.James B) → f (z J.∷ v) ≡ f v ∙ w z

    private
      inverse : (J.James B → typ (Ω Y)) → J.James B → typ (Ω Y)
      inverse f v = sym (f v)
      abstract
        at : (f : J.James B → typ (Ω Y)) → Step f → (v : J.James B) (z : typ B) →
          fst (D.diff (inverse f) v) z ≡ sym (w z)
        at f h v z = cong (_∙ f v) (cong sym (h z v) ∙ symDistr (f v) (w z))
          ∙ compPathr-cancel (f v) (sym (w z))

    abstract
      equal : (f g : J.James B → typ (Ω Y)) → f J.[] ≡ g J.[] → Step f → Step g → f ≡ g
      equal f g t h k = cong inverse (sym (retEq e (inverse f)) ∙ cong (invEq e)
        (≡-× (cong sym t) (funExt λ v → →∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ z → at f h v z ∙ sym (at g k v z)))) ∙ retEq e (inverse g))

  module On (l : ℕ) where
    open JamesCommutator.On l
    open JamesWhiteheadLetter.On l using (module D; module H; δ; single; shift)
    c′ = isConnectedSubtr' (2 + (l + d)) 2 (sphereConnected (d + d))
    module D′ = JamesWhiteheadLetter.Read B c′
    private
      f : V → L
      f v = D.decode (pairs v)
      g : V → L
      g v = fst (Ω→ H.W) (D′.decode v)
      module M = Read B H.Y (fst H.w)

      abstract
        initial : f J.[] ≡ g J.[]
        initial = D.initial ∙ sym (cong (fst (Ω→ H.W)) D′.initial ∙ snd (Ω→ H.W))

        right : M.Step g
        right z v = cong (fst (Ω→ H.W)) (D′.letter z v) ∙ Ω→pres∙ H.W _ _

        left : ((z : typ B) → δ z ≡ fst H.w z) → M.Step f
        left h z v = shift z (pairs v) ∙ cong (f v ∙_) (h z)

    abstract
      decode : T.∥ ((v : V) → D.decode (split (o , v)) ≡ fst (Ω→ H.W) (D′.decode v)) ∥₁
      decode = T.map (λ h v → cong D.decode (sym (J.unit (pairs v)))
        ∙ funExt⁻ (M.equal f g initial (left h) right) v) single

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
import Cubical.HITs.James.LoopSuspEquiv as JL
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (Inverse)
open import SevenFibreHopf using (module Adj)
import ProductInclusion
import OddJamesTransfer
import OddJamesSuspension
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
import HopfKernel.Brunerie

open import CyclicStabilization using (combine)
open import MultipleLift using (Divides; module By)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import HopfLiftDesuspension using (suspend-composite-at)
open S using (∣_∣₂)

module At (r p : ℕ) (u : Inverse p 2) (t : ℕ) where
  private
    l = r · 2
    open JamesCommutator.On l
    module J₀ = OddJamesTransfer.On r p u
    n = d + t
    U = J.James∙ B
    module P = ProductInclusion.At X U n

    second : GroupEquiv (π'Gr n U) (π'Gr (suc n) (S₊∙ (suc (d + d))))
    second = compGroupEquiv
      (π'Iso n (JL.J≃∙ΩΣ B (isConnectedSubtr' (2 + (l + d)) 2 (sphereConnected (d + d)))))
      (GroupIso→GroupEquiv (Adj.adj B n))

    Y = Susp∙ (typ X)
    module M = OddJamesSuspension.At r p u t
    project : fst (π'Gr n U) → fst (π'Gr (suc n) Y)
    project x = fst (Adj.up X n) (fst (fst (π'Iso n (JL.J≃∙ΩΣ X c)))
      (fst (π'∘∙Hom n J₀.f) (fst (fst P.pairing) (1π' (suc n) , x))))

    before : (S₊∙ (suc n) →∙ U) → S₊∙ (suc n) →∙ Ω Y
    before x = ≃∙map (JL.J≃∙ΩΣ X c) ∘∙ (J₀.f ∘∙
      ((λ z → o , fst x z) , λ i → o , snd x i))

    module W₀ = HopfKernel.Brunerie.Critical (2 + l)
    Z = Susp∙ (typ B)
    after : (S₊∙ (suc n) →∙ U) → S₊∙ (suc n) →∙ Ω Z
    after x = ≃∙map (JL.J≃∙ΩΣ B (JamesWhiteheadWords.On.c′ l)) ∘∙ x

    post : (S₊∙ (suc n) →∙ Ω Z) → S₊∙ (suc n) →∙ Ω Y
    post x = (λ z → cong (fst W₀.w) (fst x z)) , cong (cong (fst W₀.w)) (snd x)

  attach = π'∘∙Hom (suc n) W₀.w

  private
    abstract
      natural : (w : S₊∙ (suc n) →∙ Ω Z) →
        botᵣ {A = X} (suc n) (post w) ≡ W₀.w ∘∙ botᵣ {A = B} (suc n) w
      natural w = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid z i) → refl }) , rUnit refl)
        ∙ cong (_∘∙ botᵣ {A = B} (suc n) w) W₀.w∙

      read : (x : fst (π'Gr n U)) → project x ≡ fst attach (fst (fst second) x)
      read = S.elim (λ _ → S.isSetPathImplicit) λ w →
        T.rec (S.squash₂ _ _) (λ eq →
          cong (fst (Adj.up X n)) (cong ∣_∣₂
            (→∙Homogeneous≡ {f∙ = before w} {g∙ = post (after w)} (isHomogeneousPath _ _)
              (funExt λ y → eq (fst w y)
                ∙ cong (λ z → fst (Ω→ z) (fst (after w) y)) (sym W₀.w∙)
                ∙ sym (rUnit _))))
          ∙ cong ∣_∣₂ (natural (after w))) (JamesWhiteheadWords.On.decode l)

  abstract
    compare : (x : fst M.High) → fst M.axis x ≡ fst attach x
    compare x = read (invEq (fst second) x) ∙ cong (fst attach) (secEq (fst second) x)

  pair = combine M.comm M.E attach
  private module T₀ = GroupStr (snd M.Target)
  abstract
    square : Divides p pair
    square = By.identify p M.pair pair (λ { (x , y) → cong (fst M.E x T₀.·_) (compare y) }) M.square

  next = suspMapπ'Hom {A = Y} (suc n)
  abstract
    kill : (x : fst M.High) → isInKer next (fst attach x)
    kill = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong ∣_∣₂ (suspend-composite-at (d + d) (suc n) W₀.w g)
      ∙ cong (S.map (_∘∙ suspMap (suc n) g)) W₀.square-suspends-to-zero
      ∙ cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))
