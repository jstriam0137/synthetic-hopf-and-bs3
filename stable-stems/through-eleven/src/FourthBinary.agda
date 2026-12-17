{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthBinary where

private
  module FourthCyclic where
    -- A homomorphism nonzero on the quarter-turn of C₂₄₀ has
    -- at most two values of 2-power order in its kernel.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq)
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
    open import Cubical.Data.Empty as Empty using (⊥)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isInKer; IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemSeven.TorsionTransfer using (module Torsion; Comm)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemThree.FiniteFamilyBound using (ImageBound)
    open import StableStems.TwoValues using (module Pair)
    open IsGroupHom

    module Test {Y K : Group₀} (c : Comm Y) (e : GroupEquiv (ℤGroup/ 240) Y)
      (d : GroupHom Y K) where
      module V = Chart 239 Y e
      module Y = GroupStr (snd Y)
      module K = GroupStr (snd K)
      Period : ℕ → fst Y → Type₀
      Period n x = pos n ℤ[ Y ]· x ≡ Y.1g

      private
        a = pos 60 ℤ[ Y ]· V.generator
        b = pos 120 ℤ[ Y ]· V.generator
        abstract
          four : Period 4 a
          four = sym (multiply Y V.generator 4 60) ∙ V.period _
          two : Period 2 b
          two = sym (multiply Y V.generator 2 120) ∙ V.period _
        module P = Pair Y b two
        Cases : fst Y → Type₀
        Cases x = (x ≡ Y.1g) ⊎ ((x ≡ a) ⊎ ((x ≡ pos 2 ℤ[ Y ]· a) ⊎ (x ≡ pos 3 ℤ[ Y ]· a)))

        abstract
          times : (n : ℕ) → Cases (pos n ℤ[ Y ]· a)
          times zero = inl refl
          times (suc n) with times n
          ... | inl p = inr (inl (cong (a Y.·_) p ∙ Y.·IdR _))
          ... | inr (inl p) = inr (inr (inl (cong (a Y.·_) (p ∙ sym (Y.·IdR _)))))
          ... | inr (inr (inl p)) = inr (inr (inr (cong (a Y.·_) p)))
          ... | inr (inr (inr p)) = inl (cong (a Y.·_) p ∙ four)

          expanded : (m : ℕ) (x : fst Y) (F : fst Y → Type₀) →
            ((n : ℕ) → F (pos n ℤ[ Y ]· (pos m ℤ[ Y ]· V.generator))) →
            (Σ[ z ∈ fst Y ] pos m ℤ[ Y ]· z ≡ x) → F x
          expanded m x F u (z , t) = let n = fst (invEq (fst e) z)
                                         f = Torsion.scale Y c m in
            subst F (sym (homPresℤ· f V.generator (pos n)) ∙ cong (fst f) (V.generates z) ∙ t)
              (u n)

          cases : (x : fst Y) → Period 4 x → Cases x
          cases x p = expanded 60 x Cases times (V.divide 3 60 refl x p)

          pair : (x : fst Y) → Period 2 x → P.Either x
          pair x p = expanded 120 x P.Either P.times (V.divide 1 120 refl x p)

        decode : Fin 2 → fst Y
        decode (zero , _) = Y.1g
        decode (suc _ , _) = b

        label : (x : fst Y) → P.Either x → Σ[ i ∈ Fin 2 ] decode i ≡ x
        label x (inl p) = fzero , sym p
        label x (inr p) = fsuc fzero , sym p

      module Detect (nz : ¬ (pos 60 ℤ[ K ]· fst d V.generator ≡ K.1g)) where
        private
          live : ¬ isInKer d a
          live p = nz (sym (homPresℤ· d V.generator (pos 60)) ∙ p)

          abstract
            filter : (x : fst Y) → isInKer d x → Cases x → Period 2 x
            filter x k (inl r) = cong (pos 2 ℤ[ Y ]·_) r ∙ rUnitℤ· Y (pos 2)
            filter x k (inr (inl r)) = Empty.rec (live (cong (fst d) (sym r) ∙ k))
            filter x k (inr (inr (inl r))) = cong (pos 2 ℤ[ Y ]·_) r ∙ sym (multiply Y a 2 2) ∙ four
            filter x k (inr (inr (inr r))) = Empty.rec (live (sym (K.·IdR _) ∙ cong (fst d a K.·_)
              (sym k ∙ cong (fst d) r) ∙ sym (pres· (snd d) a (pos 3 ℤ[ Y ]· a)) ∙ cong (fst d) four ∙ pres1 (snd d)))
            shrink : (x : fst Y) → isInKer d x → Period 4 x → Period 2 x
            shrink x k p = filter x k (cases x p)

            step : (n : ℕ) → ((x : fst Y) → isInKer d x → Period n x → Period 2 x) →
              (x : fst Y) → isInKer d x → Period (Cubical.Data.Nat._·_ n 2) x → Period 2 x
            step n rec x k p = shrink x k (multiply Y x 2 2 ∙ rec _
              (homPresℤ· d x (pos 2) ∙ cong (pos 2 ℤ[ K ]·_) k ∙ rUnitℤ· K (pos 2))
              (sym (multiply Y x n 2) ∙ p))

        abstract
          binary : (x : fst Y) → isInKer d x → Period 64 x → Period 2 x
          binary = step 32 (step 16 (step 8 (step 4 shrink)))

          bound : {A : Type₀} (h : A → fst Y) →
            ((x : A) → isInKer d (h x)) → ((x : A) → Period 64 (h x)) → ImageBound 2 h
          bound h k p l f = T.∣ (λ i → fst (choose i)) ,
              (λ i j r → sym (snd (choose i)) ∙ cong decode r ∙ snd (choose j)) ∣₁
            where
            choose : (i : Fin l) → Σ[ j ∈ Fin 2 ] decode j ≡ h (f i)
            choose i = label (h (f i)) (pair _ (binary _ (k (f i)) (p (f i))))

private
  module FourthAdjoint where
    -- Exactness on the input side of the adjoint connecting homomorphism.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Properties using (constantPointed≡)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙∙)
    open import Cubical.Foundations.Function using (_∘_)
    import Cubical.HITs.Susp
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Morphisms using (isInKer)
    open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
    import EtaAdjointBoundary
    import AdditiveAdjunction

    private
      slide : {X : Type₀} {a b c : X} (u : a ≡ b) (v : a ≡ a) (r : b ≡ c) →
        r ∙ (sym (u ∙ r) ∙∙ v ∙∙ (u ∙ r)) ≡ (sym u ∙∙ v ∙∙ u) ∙ r
      slide u v = J (λ c r → r ∙ (sym (u ∙ r) ∙∙ v ∙∙ (u ∙ r)) ≡ (sym u ∙∙ v ∙∙ u) ∙ r)
        (sym (lUnit _) ∙ cong (λ z → sym z ∙∙ v ∙∙ z) (sym (rUnit u)) ∙ rUnit _)

    module On {Y X : Pointed₀} (h : Y →∙ Ω X) (n : ℕ) where
      module A = AdditiveAdjunction.On.At X (suc n)
      module B = AdditiveAdjunction.On.At (Ω X) n
      module D = EtaAdjointBoundary.On {X = X} h
      private
        module V = FiberSequence h
        e = ≃∙map (invEquiv∙ V.fiber-loop-equiv)
        boundary : Ω (Ω X) →∙ V.F
        boundary = (fst , refl) ∘∙ e

        collapse : {x : typ Y} (p : x ≡ pt Y) →
          Path (typ V.F) (x , cong (fst h) p ∙ snd h) (pt V.F)
        collapse p = (λ i → p i , ((λ j → fst h (p (i ∨ j))) ∙ snd h)) ∙ ΣPathP (refl , sym (lUnit (snd h)))
          -- endpoint normalized below

        null : (f : S₊∙ (suc (suc n)) →∙ Y) →
          boundary ∘∙ B.down (h ∘∙ f) ≡ const∙ _ _
        null f = constantPointed≡ _ (funExt λ z → ΣPathP (refl ,
            (slide (cong (fst h) (snd f)) (cong (fst h) (cong (fst f)
              (Cubical.HITs.Susp.toSusp B.D z))) (snd h)
            ∙ cong (_∙ snd h) (sym (cong-∙∙ (fst h) (sym (snd f)) _ (snd f)))))
          ∙ collapse (fst (AdditiveAdjunction.On.At.down Y n f) z))

      abstract
        killed : (x : π' (suc (suc n)) Y) →
          isInKer (D.δ n) (Iso.inv (fst A.adj) (fst (π'∘∙Hom (suc n) h) x))
        killed = S.elim (λ _ → S.isSetPathImplicit) λ f →
          cong (S.map ((fst , refl) ∘∙_) ∘ S.map (e ∘∙_) ∘ Iso.fun (fst B.adj))
            (Iso.sec (fst A.adj) S.∣ h ∘∙ f ∣₂)
          ∙ cong S.∣_∣₂ (sym (∘∙-assoc (fst , refl) e (B.down (h ∘∙ f))) ∙ null f)

    open import Cubical.HITs.Susp using (north; south; merid; Susp∙)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)

    module Suspended {Y X : Pointed₀} (h : Y →∙ Ω (Susp∙ (typ X))) (n : ℕ) where
      private
        module C = On {X = Susp∙ (typ X)} h n
      abstract
        killed : (x : π' (suc (suc n)) Y) →
          isInKer (C.D.δ n) (S.map (botᵣ {A = X} (suc (suc n))) (fst (π'∘∙Hom (suc n) h) x))
        killed = S.elim (λ _ → S.isSetPathImplicit) λ f →
          cong (fst (C.D.δ n)) (cong S.∣_∣₂
            (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)))
          ∙ C.killed S.∣ f ∣₂

-- The exceptional boundary sees the order-four subgroup of π₁₆(S⁹).
-- Hence the fourth James invariant on 2-primary classes is binary.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FiveFibre using (James; Agreement)
open import SevenFibreHopf using (module Adj)
open import QuaternionicImage using (B; G)
open import MarkedSeventh using (seventh-stem)
open import UnstableClient using (fourteen-seven)
import OddFourthReduction
open OddFourthReduction.Coordinates using (top; module V)
import EtaFourfold
import EtaEvenImage
import EtaOddLift

X = π'Gr 15 (S₊∙ 5)
Y = π'Gr 15 (S₊∙ 9)
module Five = Torsion X (π'-comm 14 {A = S₊∙ 5}) 64

module On (h : James) (p : Agreement h) where
  module A = EtaOddLift.On h p
  module E = EtaFourfold.Test (π'-comm 12 {A = S₊∙ 7}) top fourteen-seven (seventh-stem 0)
  private
    H₀ = compGroupHom (Adj.down (S₊∙ 4) 14)
      (compGroupHom (π'∘∙Hom 14 h) (Adj.up (S₊∙ 8) 14))
    embed : GroupHom Five.group X
    embed = fst , makeIsGroupHom (λ _ _ → refl)

  H : GroupHom Five.group Y
  H = compGroupHom embed H₀

  private
    n = fst A.d V.generator
    abstract
      lift-live : (a : fst G) → fst A.i a ≡ pos 15 ℤ[ A.K ]· n →
        ¬ (pos 60 ℤ[ A.K ]· n ≡ 1π' 14)
      lift-live a t q = T.rec isProp⊥ (λ { (v , e , b , u , w) → D.impossible v e b u w })
        (EtaEvenImage.On.witness h p)
        where
        u : isInKer A.i (pos 4 ℤ[ G ]· a)
        u = homPresℤ· A.i a (pos 4) ∙ cong (pos 4 ℤ[ A.K ]·_) t
          ∙ sym (multiply A.K n 4 15) ∙ q
        v : pos 4 ℤ[ B ]· fst EtaOddLift.read a ≡ 1π' 14
        v = sym (homPresℤ· EtaOddLift.read a (pos 4)) ∙ A.kernel _ u
        module D = E.Detect (π'-comm 12 {A = A.J.F.fib}) A.i A.d A.kernel a t v

      live : ¬ (pos 60 ℤ[ A.K ]· n ≡ 1π' 14)
      live q = T.rec isProp⊥ (λ { (a , t) → lift-live a t q }) A.lift₁₅

      killed : (x : fst Five.group) → isInKer A.d (fst H x)
      killed x = FourthAdjoint.Suspended.killed {X = S₊∙ 8} h 13 (fst (Adj.down (S₊∙ 4) 14) (fst x))

      period : (x : fst Five.group) → pos 64 ℤ[ Y ]· fst H x ≡ 1π' 16
      period x = sym (homPresℤ· H₀ (fst x) (pos 64)) ∙ cong (fst H₀) (snd x)
        ∙ IsGroupHom.pres1 (snd H₀)

    module C = FourthCyclic.Test (π'-comm 14 {A = S₊∙ 9}) (seventh-stem 0) A.d

  abstract
    bound : ImageBound 2 (fst H)
    bound = C.Detect.bound live (fst H) killed period
