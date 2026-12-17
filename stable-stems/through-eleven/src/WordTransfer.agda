{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordTransfer where

private
  module MultipleSuspension where
    private
      module MultipleFibre where
        -- The two neighbouring terms in the LES supply compatible lifts.
        open import Cubical.Foundations.Prelude
        open import Cubical.Foundations.Pointed
        open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
        open import Cubical.Functions.Embedding using (isEmbedding)
        open import Cubical.Homotopy.Connected using (isConnected)
        open import Cubical.Homotopy.Group.Base using (π'-comm)
        open import Cubical.Homotopy.Group.LES using (module π'LES)
        open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
        open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
        open import FibreCohomology using (fibre; pull)
        open import LoopDetection using (Mod; Killed)
        open import MultipleLift using (Divides; module By)
        import MultipleDetection

        module On (m n : ℕ) {A B : Pointed₀} (f : A →∙ B) (c : isConnected 3 (typ B)) where
          module Q = π'LES f

          Test : Type₁
          Test = (D : AbGroup ℓ-zero) → Killed m (AbGroup→Group D) →
            isEmbedding (pull (fst f) (EM D (5 + n)))

          module With (connected : isConnected 4 (typ Q.fib)) where
            module V = MultipleDetection.By.On m Q.fib connected
            module I = V.L.At n
            module J = V.L.At (suc n)
            module D = By.Exact m (Q.fib→A (3 + n)) (Q.A→B (3 + n)) (Q.B→fib (2 + n))
              (Q.Ker-A→B⊂Im-fib→A (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))
              (Q.Ker-B→fib⊂Im-A→B (2 + n)) (Q.Im-A→B⊂Ker-B→fib (2 + n))
              (π'-comm (2 + n) {A = A})

            abstract
              from-fibre : Mod m Q.fib (4 + n) → Divides m (Q.A→B (3 + n))
              from-fibre h = D.square (J.divide v) (I.cancel v)
                where v : isContr (fst (Cubical.Homotopy.Group.Base.π'Gr (suc n) V.L.W))
                      v = V.vanishing (suc n) h

              from-test : Test → Divides m (Q.A→B (3 + n))
              from-test h = from-fibre (λ D k → fibre (fst f) c D (4 + n) (h D k) (pt B))

    -- Adjunction carries the single LES test to the two actual
    -- suspension homomorphisms. No stabilization range is assumed.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
    import Cubical.Data.Nat.Properties
    open import Cubical.Data.Nat.Order using (suc-≤-suc; zero-≤; ≤-+-≤)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (toSuspPointed; toSusp; fromSusp→toΩ; ΩSuspAdjointIso)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□; botᵣIso)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Algebra.Group.MorphismProperties
      using (compGroupHom; compGroupIso; GroupIso→GroupEquiv; invGroupIso; GroupIso→GroupHom)
    open import MultipleLift using (Divides; module By)
    import AdditiveAdjunction

    module On (d : ℕ) where
      X = S₊∙ (3 + d)
      Z = S₊∙ (4 + d)
      W = S₊∙ (5 + d)
      σ = toSuspPointed X
      τ = toSuspPointed Z
      j : X →∙ Ω (Ω W)
      j = Ω→ τ ∘∙ σ
      abstract
        connected : isConnectedFun 4 (fst j)
        connected = isConnectedComp _ _ 4
          (isConnectedΩ→ 4 τ (isConnectedFun≤ 5 _ _
            (≤-+-≤ {n = 4 + d} {k = 4 + d} (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))) (suc-≤-suc (suc-≤-suc zero-≤)))
            (isConnectedσ (3 + d) {A = Z} (sphereConnected (4 + d)))))
          (isConnectedFun≤ 4 _ _
            (≤-+-≤ {n = 3 + d} {k = 3 + d} (suc-≤-suc (suc-≤-suc zero-≤)) (suc-≤-suc (suc-≤-suc zero-≤)))
            (isConnectedσ (2 + d) {A = X} (sphereConnected (3 + d))))

        target : isConnected 3 (typ (Ω (Ω W)))
        target = isConnectedPath 3 (isConnectedPath 4
          (isConnectedSubtr 5 (suc d) (subst (λ k → isConnected k (typ W))
            (Cubical.Data.Nat.Properties.+-comm 5 (suc d)) (sphereConnected (5 + d)))) _ _) _ _

      module At (m n : ℕ) where
        r = 3 + n
        module C = MultipleFibre.On m n j target
        E = compGroupHom (suspMapπ'Hom {A = X} r) (suspMapπ'Hom {A = Z} (suc r))
        private
          module P = AdditiveAdjunction.On.At W (suc r)
          module Q = AdditiveAdjunction.On.At (Ω W) r
          adj = compGroupIso P.adj Q.adj
          u = invGroupIso adj
          h = GroupIso→GroupHom u
          a = C.Q.A→B r

          once : {A : Pointed₀} (k : ℕ) (g : S₊∙ (suc k) →∙ A) →
            fromSusp→toΩ (suspMap k g) ≡ toSuspPointed A ∘∙ g
          once {A} k g = cong fromSusp→toΩ (bot□ {A = A} k g)
            ∙ Iso.ret (botᵣIso {A = A} (suc k)) _

          twice : (g : S₊∙ (suc r) →∙ X) →
            Q.down (P.down (suspMap (suc r) (suspMap r g))) ≡ j ∘∙ g
          twice g = cong Q.down (once (suc r) (suspMap r g))
            ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
              (funExt (λ x → Ω→∘ τ (suspMap r g) (toSusp (S₊∙ (suc r)) x)
                ∙ cong (fst (Ω→ τ)) (cong (λ f → fst f x) (once r g))))

          align : (x : fst (π'Gr r X)) → fst (compGroupHom a h) x ≡ fst E x
          align = S.elim (λ _ → S.isSetPathImplicit) λ g →
            cong (fst h) (cong S.∣_∣₂ (sym (twice g))) ∙ Iso.ret (fst adj) _

        abstract
          transfer : C.Test → Divides m E
          transfer t = By.identify m (compGroupHom a h) E align
            (By.compose m a h (C.With.from-test (connected refl) t)
              (By.equivalence m (GroupIso→GroupEquiv u)))

-- For stem eleven the highest graph test in dimension d is d+15.
-- The corresponding word products have total degree at most d+14.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (suc-≤-suc; zero-≤; ≤-refl; ≤-+-≤)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedFun≤)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import LoopDetection using (Killed)
open import MultipleLift using (Divides)
import WordRange
import WordTest

module On (g : ℕ) where
  d = 4 + g
  letters : isConnectedFun (2 + d) (toSusp (S₊∙ d))
  letters = isConnectedFun≤ (2 + d) (d + d) _
    (≤-+-≤ (suc-≤-suc (suc-≤-suc zero-≤)) ≤-refl)
    (isConnectedσ (3 + g) {A = S₊∙ d} (sphereConnected d))
  module W = WordRange.On (2 + g) letters
  module S = MultipleSuspension.On g
  module By (m : ℕ) where
    module V = S.At m (10 + g)
    Test : Type₁
    Test = (A : AbGroup ℓ-zero) → Killed m (AbGroup→Group A) →
      W.At.R.H.C.All A (19 + g)
    abstract
      transfer : Test → Divides m V.E
      transfer t = V.transfer λ A h → isEquiv→isEmbedding
        (WordTest.On.restriction S.X W.c A (15 + g)
          (W.At.R.H.promote A (19 + g) (t A h)))
