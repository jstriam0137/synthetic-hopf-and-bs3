{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveDoubleUpper where

-- The finite-coefficient tests work without assuming division
-- on the source group. The covers follow from the adjacent
-- odd spheres and exactness of the homotopy sequence.

open import Cubical.Foundations.Prelude

private module CoveredBoundary where
  -- A consecutive gap in a comparison target identifies two
  -- consecutive groups with those of the fibre. Finite tests in
  -- higher degrees then give divisibility on the source.

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Homotopy.Connected
  open import PrimaryVanishing using (Free)
  open import RelativeMultiple using (Divisible)
  open import LoopDetection using (Mod)

  private module CoveredDetection where
    -- Continue a finite-coefficient comparison as long as the adjacent
    -- homotopy groups have finite covers. The induction parameter is
    -- connectivity of the fibre of multiplication on the loop space.
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Isomorphism using (isoToEquiv)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π-comm; π'Gr≅πGr)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
    open import FibreCohomology using (loop-space; between; down)
    open import FiniteSurjections using (Covered; via; along)
    open import TripleCriterion using (higher)
    open import FiniteCoefficientDetection using (Test; forward)
    import FiniteCoefficientDetection as C
    import LoopMultiple
    import AdditiveAdjunction

    module On (m : ℕ) (X : Pointed₀) (c : isConnected 4 (typ X)) where
      module A = C.By.On m X c

      private sc = isConnectedPath 3 c (pt X) (pt X)

      At : ℕ → Type₀
      At n = isConnected (3 + n) (typ A.L.W)

      abstract
        begin : (n : ℕ) → Mod m X (3 + n) → At n
        begin n = A.connected (suc n)

      module Step (n : ℕ) (p : Free m (π'Gr (2 + n) X))
        (h : Covered (fst (π'Gr (3 + n) X))) (a : At n) (b : Test m X (4 + n)) where
        module V = A.At n p using (M; d; kill; sur)
        private
          j = 1 + n
          z = π'Gr≅πGr j A.L.W
          e = AdditiveAdjunction.On.At.adj X (2 + n)
          small : Covered (fst V.M)
          small = along (fst V.d) V.sur (via (isoToEquiv (fst e)) h)

          abstract
            vanish : isContr (fst V.M)
            vanish = isOfHLevelRetractFromIso 0 (fst z)
              (C.By.detect m j A.L.W a (π-comm n {A = A.L.W}) (forward z m V.kill)
                (via (isoToEquiv (fst z)) small)
                (λ G k u → let w = loop-space X (isConnectedSubtr 3 1 c) G (3 + n) (b G k u)
                  in between (fst (LoopMultiple.On.pow X m)) sc G (2 + n) w w refl))

        abstract
          next : At (suc n)
          next = higher A.L.W j a vanish

          divide : Divisible m (π'Gr (3 + n) X)
          divide = A.L.At.divide j vanish

  open import Cubical.Foundations.Equiv using (invEquiv)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
  open import FiniteSurjections using (Covered; via)
  open import FiniteCoefficientDetection using (Test)
  open import FibreCohomology using (down)
  open import DivisibleExtension using (quotient)

  open IsGroupHom

  module Along {X Y : Pointed₀} (τ : X →∙ Y) (m : ℕ) where
    module L = π'LES τ
    V = L.fib
    Gap : ℕ → Type₀
    Gap r = isContr (fst (π'Gr r Y))

    private
      abstract
        inject : (r : ℕ) → Gap (suc r) → isInjective (L.fib→A r)
        inject r z x t = T.rec (S.squash₂ _ _) (λ { (v , e) →
          sym e ∙ cong (fst (L.B→fib r)) (isContr→isProp z _ _) ∙ pres1 (snd (L.B→fib r)) })
          (L.Ker-fib→A⊂Im-B→fib r x t)

        liftable : (r : ℕ) → Gap r → isSurjective (L.fib→A r)
        liftable r z x = L.Ker-A→B⊂Im-fib→A r x (isContr→isProp z _ _)

        free : (r : ℕ) → Gap (suc r) → Free m (π'Gr r X) → Free m (π'Gr r V)
        free r z u x t = inject r z x (u _
          (sym (homPresℤ· (L.fib→A r) x (pos m)) ∙ cong (fst (L.fib→A r)) t ∙ pres1 (snd (L.fib→A r))))

        small : (r : ℕ) → Gap r → Gap (suc r) →
          Covered (fst (π'Gr r X)) → Covered (fst (π'Gr r V))
        small r a b = via (invEquiv (fst (BijectionIsoToGroupEquiv
          (bijIso (L.fib→A r) (inject r b) (liftable r a)))))

    module C (c : isConnected 4 (typ V)) = CoveredDetection.On m V c

    -- Each further comparison needs one new gap and one finite
    -- test. The next step uses the connectivity just obtained.
    module Continue (n : ℕ) (c : isConnected 4 (typ V)) (a : Gap (3 + n))
      (b : Gap (4 + n)) (p : Free m (π'Gr (2 + n) X))
      (h : Covered (fst (π'Gr (3 + n) X))) (l : C.At c n) (t : Test m V (4 + n)) where
      module A = C.Step c n (free (2 + n) a p) (small (3 + n) a b h) l t
      open A public using (next)

      abstract
        divide : Divisible m (π'Gr (3 + n) X)
        divide = quotient m (L.fib→A (3 + n)) (liftable (3 + n) a) A.divide

    module First (n : ℕ) (c : isConnected 4 (typ V)) (a : Gap (3 + n))
      (b : Gap (4 + n)) (p : Free m (π'Gr (2 + n) X))
      (h : Covered (fst (π'Gr (3 + n) X))) (l : Mod m V (3 + n)) (t : Test m V (4 + n)) where
      open Continue n c a b p h (C.begin c n l) t public

    module At (n : ℕ) (c : isConnected 4 (typ V)) (a : Gap (3 + n))
      (b : Gap (4 + n)) (d : Gap (5 + n)) (p : Free m (π'Gr (2 + n) X))
      (q : Free m (π'Gr (3 + n) X)) (h : Covered (fst (π'Gr (3 + n) X)))
      (k : Covered (fst (π'Gr (4 + n) X))) (l : Mod m V (3 + n)) (t : Test m V (5 + n)) where
      private
        module A = First n c a b p h l (λ G r u → down G (4 + n) (t G r u)) using (next)
        module B = Continue (suc n) c b d q k A.next t using (divide; next)

      open B public using (divide; next)

      module Further (e : Gap (6 + n)) (r : Free m (π'Gr (4 + n) X))
        (w : Covered (fst (π'Gr (5 + n) X))) (u : Test m V (6 + n)) =
        Continue (suc (suc n)) c d e r w next u

      further = Further.divide

private module OddFibreCover where
  -- The two adjacent odd spheres give finite covers of the higher
  -- homotopy groups of the double suspension fibre.

  open import Cubical.Data.FinSet.Base using (isFinSet)

  private module ExactFiniteCover where
    -- For A → B → C → D exact at B and C, finite A, C and D give
    -- a finite cover of B. We only choose lifts over the finite kernel.
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.FinSet.Constructors using (isFinSet×; isFinSetFiber)
    open import Cubical.Data.FinSet.FiniteChoice using (choice)
    open import Cubical.Functions.Surjection using (isSurjection)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
    open import FiniteSurjections using (Covered; along; finite)
    open IsGroupHom

    module At {A B C D : Group₀} (i : GroupHom A B) (d : GroupHom B C) (j : GroupHom C D)
      (ker : (x : fst B) → isInKer d x → isInIm i x)
      (zero : (x : fst C) → isInIm d x → isInKer j x)
      (exact : (x : fst C) → isInKer j x → isInIm d x) where
      private
        module V = GroupStr (snd B)
        module W = GroupStr (snd C)
        K = fiber (fst j) (GroupStr.1g (snd D))
        L : K → Type₀
        L y = fiber (fst d) (fst y)

        module Chosen (s : (y : K) → L y) where
          value : fst A × K → fst B
          value (a , y) = fst i a V.· fst (s y)

          abstract
            sur : isSurjection value
            sur b = T.map (λ { (a , q) → (a , y) , cong (λ x → x V.· v) q
              ∙ sym (V.·Assoc _ _ _) ∙ cong (b V.·_) (V.·InvL v) ∙ V.·IdR b })
              (ker (b V.· V.inv v) (pres· (snd d) _ _
                ∙ cong (fst d b W.·_) (presinv (snd d) v ∙ cong W.inv (snd (s y)))
                ∙ W.·InvR _))
              where
              y : K
              y = fst d b , zero _ T.∣ b , refl ∣₁
              v : fst B
              v = fst (s y)

      abstract
        covered : isFinSet (fst A) → isFinSet (fst C) → isFinSet (fst D) → Covered (fst B)
        covered a c d' = T.rec T.squash₁ (λ s → along (Chosen.value s) (Chosen.sur s)
          (finite (isFinSet× (_ , a) (_ , small))))
          (choice (K , small) L (λ y → exact (fst y) (snd y)))
          where
          small : isFinSet K
          small = isFinSetFiber (_ , c) (_ , d') (fst j) _

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import FiniteSurjections using (Covered)
  open import OddSphereFiniteness using (module Odd)
  import DoubleUnit

  module At (j : ℕ) where
    g = j · 2
    module A = DoubleUnit.On (S₊∙ (3 + g))
    module Q = π'LES A.j
    R = Ω (Ω A.R)

    abstract
      upper : (t : ℕ) → isFinSet (fst (π'Gr (3 + (t + g)) R))
      upper t = EquivPresIsFinSet (isoToEquiv (fst (A.At.e (3 + (t + g)))))
        (subst (λ r → isFinSet (fst (π'Gr r A.R))) arithmetic (Odd.finite (suc j) t))
        where
        arithmetic : 3 + (t + (2 + g)) ≡ 5 + (t + g)
        arithmetic = solveℕ!

      covered : (t : ℕ) → Covered (fst (π'Gr (3 + (t + g)) Q.fib))
      covered t = ExactFiniteCover.At.covered (Q.B→fib n) (Q.fib→A n) (Q.A→B n)
        (Q.Ker-fib→A⊂Im-B→fib n) (Q.Im-fib→A⊂Ker-A→B n) (Q.Ker-A→B⊂Im-fib→A n)
        (upper (suc t)) (Odd.finite j t) (upper t)
        where
        n : ℕ
        n = 3 + (t + g)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; GroupIso→GroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroupPath)
open import RelativeMultiple using (Divisible)
open import GeneratedFrames using (Generated)
open import PrimaryVanishing using (Free)
open import DivisibleExtension using (quotient)
open import MultipleLift using (Divides)
open import FibreCohomology using (down)
open import FiveResidual using (j; Y; F; module Q)
open import LengthFive using () renaming (module F to Word)
open import FiveDoubleCore using (module U; high)
open import FiniteBoundaryDivision using (Ab)
open import OddSphereFiniteness using (module Odd)

import FiveUpperResidual as Row

open import Cubical.Homotopy.Group.LES using (module π'LES)
open import LoopDetection using (Mod)
open import FiniteCoefficientDetection using (Test)
import BoundedImageSequence as Exact
import BoundaryDivision

private
  module A = U.At 20
  module C = OddFibreCover.At 0 using (covered)
  module M = BoundaryDivision.At j 5 17 using (lift-boundary)
  B = Ω (Ω (S₊∙ 5))

  module Previous (n : ℕ) where
    module V = U.At (suc n)
    abstract
      free : Generated (Ab (2 + n) (S₊∙ 5)) → Divisible 5 (π'Gr (3 + n) (S₊∙ 5)) →
        Free 5 (π'Gr n (S₊∙ 3)) → Free 5 (π'Gr n F)
      free g h = Exact.At.free 5 {V = Ab n B} (Q.B→fib n) (Q.fib→A n)
        (Q.Ker-fib→A⊂Im-B→fib n)
        (subst Generated (fst (AbGroupPath _ _) (GroupIso→GroupEquiv V.e)) g)
        (quotient 5 (GroupIso→GroupHom V.e)
          (λ x → T.∣ Iso.inv (fst V.e) x , Iso.sec (fst V.e) x ∣₁) h)

module From (p : Free 5 (π'Gr 18 (S₊∙ 3))) (h : Divisible 5 (π'Gr 21 (S₊∙ 5)))
  (lo : isContr (fst (π'Gr 19 Y))) (mid : isContr (fst (π'Gr 20 Y)))
  (hi : isContr (fst (π'Gr 21 Y))) (w : T.∥ Row.Comparison Y ∥₁) where

  abstract
    previous : Free 5 (π'Gr 18 F)
    previous = Previous.free 18 (Odd.generated 1 16) h p

    boundary : Divisible 5 (π'Gr 19 F)
    boundary x = T.rec T.squash₁ (λ { (τ , a , u) →
      CoveredBoundary.Along.First.divide τ 5 16 (isConnectedFunCancel' (fst τ) (λ _ → tt) 4
        (isConnected→isConnectedFun 5 high)
        (isConnected→isConnectedFun 4 (Word.S.connected refl)) (pt Y))
        lo mid previous (C.covered 16) a (λ G r t → down G 20 (u G r t)) x }) w

    test : Divides 5 (U.At.E 19)
    test = U.At.transfer 19 5 (BoundaryDivision.At.lift-boundary j 5 16 boundary (λ x _ → previous x))

  module Next (q : Free 5 (π'Gr 19 (S₊∙ 3))) (k : Divisible 5 (π'Gr 22 (S₊∙ 5))) where
    abstract
      current : Free 5 (π'Gr 19 F)
      current = Previous.free 19 (Odd.generated 1 17) k q

      divide : Divisible 5 (π'Gr 20 F)
      divide x = T.rec T.squash₁ (λ { (τ , a , u) →
        CoveredBoundary.Along.At.divide τ 5 16 (isConnectedFunCancel' (fst τ) (λ _ → tt) 4
          (isConnected→isConnectedFun 5 high)
          (isConnected→isConnectedFun 4 (Word.S.connected refl)) (pt Y))
          lo mid hi previous current (C.covered 16) (C.covered 17) a u x }) w

      division : Divides 5 A.E
      division = A.transfer 5 (M.lift-boundary divide (λ x _ → current x))

      source : Divisible 5 (π'Gr 20 (S₊∙ 3))
      source x = T.rec T.squash₁ (λ { (y , t) →
        T.map (λ { (z , a , _) → z , a }) (division x y t) }) (k (fst A.E x))

    module Further (r : Free 5 (π'Gr 20 (S₊∙ 3))) (t : Divisible 5 (π'Gr 23 (S₊∙ 5)))
      (top : isContr (fst (π'Gr 22 Y))) (data₂₂ : T.∥ Row.Extension Y ∥₁) where
      private
        module D = U.At 21 using (E; transfer)
        module B₁ = BoundaryDivision.At j 5 18 using (lift-boundary)

      abstract
        free : Free 5 (π'Gr 20 F)
        free = Previous.free 20 (Odd.generated 1 18) t r

        further : Divisible 5 (π'Gr 21 F)
        further x = T.rec T.squash₁ (λ { (τ , a , u) →
          CoveredBoundary.Along.At.further τ 5 16 (isConnectedFunCancel' (fst τ) (λ _ → tt) 4
            (isConnected→isConnectedFun 5 high)
            (isConnected→isConnectedFun 4 (Word.S.connected refl)) (pt Y))
            lo mid hi previous current (C.covered 16) (C.covered 17) a
            (λ G e k₀ → down G 21 (u G e k₀)) top free (C.covered 18) u x }) data₂₂

        divisions : Divides 5 D.E
        divisions = D.transfer 5 (B₁.lift-boundary further (λ x _ → free x))

        above : Divisible 5 (π'Gr 21 (S₊∙ 3))
        above x = T.rec T.squash₁ (λ { (y , a) →
          T.map (λ { (z , p , _) → z , p }) (divisions x y a) }) (t (fst D.E x))

      module Final (s : Free 5 (π'Gr 21 (S₊∙ 3))) (v : Divisible 5 (π'Gr 24 (S₊∙ 5)))
        (end : isContr (fst (π'Gr 23 Y))) (data₂₃ : T.∥ Row.Through 23 Y ∥₁) where
        private
          module E = U.At 22 using (E; transfer)
          module B₂ = BoundaryDivision.At j 5 19 using (lift-boundary)

          abstract
            now : Free 5 (π'Gr 21 F)
            now = Previous.free 21 (Odd.generated 1 19) v s

          module Along (τ : F →∙ Y) (a : Mod 5 (π'LES.fib τ) 19)
            (b : Test 5 (π'LES.fib τ) 23) where
            module L = CoveredBoundary.Along τ 5 using (module At; module Continue)
            c = isConnectedFunCancel' (fst τ) (λ _ → tt) 4
              (isConnected→isConnectedFun 5 high)
              (isConnected→isConnectedFun 4 (Word.S.connected refl)) (pt Y)
            module Start = L.At 16 c lo mid hi previous current (C.covered 16) (C.covered 17) a
              (λ G e k₀ → down G 21 (down G 22 (b G e k₀))) using (module Further)
            module Middle = Start.Further top free (C.covered 18)
              (λ G e k₀ → down G 22 (b G e k₀)) using (next)
            module Finish = L.Continue 19 c top end now (C.covered 19) Middle.next b

        abstract
          boundary₂₂ : Divisible 5 (π'Gr 22 F)
          boundary₂₂ x = T.rec T.squash₁ (λ { (τ , a , b) → Along.Finish.divide τ a b x }) data₂₃

          lift₂₂ : Divides 5 E.E
          lift₂₂ = E.transfer 5 (B₂.lift-boundary boundary₂₂ (λ x _ → now x))

          source₂₂ : Divisible 5 (π'Gr 22 (S₊∙ 3))
          source₂₂ x = T.rec T.squash₁ (λ { (y , a) →
            T.map (λ { (z , p , _) → z , p }) (lift₂₂ x y a) }) (v (fst E.E x))
