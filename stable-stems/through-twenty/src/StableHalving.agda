{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableHalving where

-- An Adams stage with a cohomological comparison on the Moore cone.
-- Only the interval up to the target, plus injectivity one step higher,
-- is used. Division takes place on the stage itself.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import BinaryHurewicz using (module Doubling)

private module BinaryComparison where
  -- Comparing a bounded 2-primary space with a single mod-two EM space.
  -- Cohomology through the desired degree, with injectivity in one
  -- additional degree, suffices. No convergence assumption enters.
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; suc-≤-suc)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; module FiberLES)
  open import HopfInvariantOne.Serre.HomotopyVanishing using (connected-homotopy-contractible)
  import HopfInvariantOne.Geometry.EMHomotopySupport as Support
  open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
  open import BinaryFrames using (Two; twice)
  import BinaryHurewicz as H
  import StableFiberCohomology as Exact
  open import FiniteApproximations using (FiniteType; sum)
  import FiniteTowerSpaces as Spaces
  open IsGroupHom

  abstract
    natural : {V W : AbGroup ℓ-zero} (f : AbGroupHom V W) (k : ℕ) (x : fst V) →
      fst f (fst (Doubling.power V k) x) ≡ fst (Doubling.power W k) (fst f x)
    natural f zero x = refl
    natural {W = W} f (suc k) x = pres· (snd f) _ _
      ∙ cong₂ (AbGroupStr._+_ (snd W)) (natural f k x) (natural f k x)

  module At (n gap : ℕ) {A : Pointed₀} (c : isConnected (4 + n) (typ A)) (small : FiniteType (typ A))
    (f : A →∙ EM∙ ℤ/2 (4 + (gap + n))) where
    private
      module S = Support.Support ℤ/2 using (EM-supported-equivalence; off-degree-contractible)
      m = 4 + (gap + n)
      B = EM∙ ℤ/2 m
      module E = FiberLES f using (F; boundary; forward; kernel-forward; kernel-projection; projection)
      module F = Exact.At (suc n) f (isConnectedSubtr (3 + n) 1 c)
        (connected-type-≤ (4 + n) m
          (Cubical.Data.Nat.Order.≤-+ˡ {k = 4} Cubical.Data.Nat.Order.≤SumRight)
          (isConnectedSubtr m 1 (isConnectedEM m))) using (module Range; connected; limit)

      finite : FiniteType (typ E.F)
      finite k = sum _ (small k) (λ a → Spaces.Binary.path (3 + (gap + n)) (fst f a) k)

      two : (r : ℕ) → Two (πAb r B)
      two r x = sym (retEq (fst e) _)
        ∙ cong (invEq (fst e)) (pres· (snd e) x x ∙ funExt (λ i → twice 0 (fst (fst e) x i))
          ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _
        where e = S.EM-supported-equivalence r m

      exponent : (r k : ℕ) → Doubling.Exponent (πAb r A) k → Doubling.Exponent (πAb r E.F) (suc k)
      exponent r k h x = T.rec (AbGroupStr.is-set (snd (πAb r E.F)) _ _)
        (λ { (z , p) → cong₂ (AbGroupStr._+_ (snd (πAb r E.F))) (sym p) (sym p)
          ∙ sym (pres· (snd (E.boundary r)) z z) ∙ cong (fst (E.boundary r)) (two (suc r) z)
          ∙ pres1 (snd (E.boundary r)) })
        (E.kernel-projection r _ (natural (E.projection r) k x ∙ h _))

    module Range (d k : ℕ) (bound : 3 + (d + n) ≤ F.limit)
      (period : (i : ℕ) → i ≤ d → Doubling.Exponent (πAb (i + n) A) k)
      (onto : (i : ℕ) → i ≤ d → isSurjective (coHomHom∙ {G = ℤ/2} (2 + (i + n)) f))
      (mono : (i : ℕ) → i ≤ d → isInjective (coHomHom∙ {G = ℤ/2} (3 + (i + n)) f)) where
      private
        module R = H.Range E.F n (suc k) F.connected finite using (through)

      abstract
        connected : isConnected (4 + (d + n)) (typ E.F)
        connected = R.through d (λ i h → exponent (i + n) k (period i h))
          (λ i h → F.Range.vanish ℤ/2 (2 + (i + n))
            (≤-trans (suc-≤-suc (suc-≤-suc (suc-≤-suc (Cubical.Data.Nat.Order.≤-+ʳ h)))) bound)
            (onto i h) (mono i h))

        injective : isInjective (E.forward (d + n))
        injective x p = T.rec (AbGroupStr.is-set (snd (πAb (d + n) A)) _ _)
          (λ { (y , e) → sym e ∙ cong (fst (E.projection (d + n))) (isContr→isProp
            (connected-homotopy-contractible E.F (2 + (d + n)) connected) y _)
            ∙ pres1 (snd (E.projection (d + n))) })
          (E.kernel-forward (d + n) x p)

        off : (m ≡ 2 + (d + n) → ⊥) → isContr (π (2 + (d + n)) A)
        off h = AbGroupStr.0g (snd (πAb (d + n) A)) , λ x →
          sym (injective x (isContr→isProp (S.off-degree-contractible (d + n) m h) _ _))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; suc-≤-suc; ≤-+ʳ)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import SuspensionMoore as Cone

open import FiniteApproximations using (FiniteType)

module At (n : ℕ) (X : Pointed₀) (c : isConnected (3 + n) (typ X))
  (small : FiniteType (typ X)) where
  module M = Cone.At n X c

  module Range (j gap : ℕ) (bound : 6 + (j + n) ≤ M.limit)
    (f : M.C →∙ EM∙ ℤ/2 (4 + (gap + n)))
    (off : 4 + (gap + n) ≡ 5 + (j + n) → ⊥)
    (onto : (i : ℕ) → i ≤ 3 + j → isSurjective (coHomHom∙ {G = ℤ/2} (2 + (i + n)) f))
    (mono : (i : ℕ) → i ≤ 3 + j → isInjective (coHomHom∙ {G = ℤ/2} (3 + (i + n)) f)) where
    private
      d = 3 + (j + n)
      module R = BinaryComparison.At.Range n gap M.connected (M.finite small) f (3 + j) 2 bound
        (λ i h → M.in-range (i + n)
          (≤-trans (suc-≤-suc (suc-≤-suc (suc-≤-suc (≤-+ʳ h)))) bound)) onto mono using (off)

    abstract
      vanishing : isContr (π (2 + d) M.C)
      vanishing = R.off off

      spheres : (x : π' (suc d) X) → T.∥ Σ[ y ∈ π' (suc d) X ] ·π' d y y ≡ x ∥₁
      spheres = M.halve d bound vanishing

      loops : isSurjective (Doubling.power (πAb (2 + (j + n)) X) 1)
      loops x = let e = π'Gr≅πGr d X in
        T.map (λ { (v , p) → Iso.fun (fst e) v , sym (IsGroupHom.pres· (snd e) v v)
          ∙ cong (Iso.fun (fst e)) p ∙ Iso.sec (fst e) x }) (spheres (Iso.inv (fst e) x))
