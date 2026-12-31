{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaArithmetic where

module Translation where
  -- When the postcomposition term vanishes, any indexing of the
  -- precomposition image gives the same indexing of the bracket.
  -- The result concerns the actual set of members, including its origin.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (_≃_)
  open import Cubical.Foundations.HLevels using (isSetΣSndProp)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Functions.Embedding using (injEmbedding)
  open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  import TodaCoset

  module For {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
    (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    module Q = TodaCoset.For f g h
    open Q using (G; L; R; pre; post)
    open Q.B.K using (Candidate)
    private module U = GroupStr (snd G)

    module With (c : Candidate) (kill : (v : fst R) → isInKer post v)
      {I : Type} (value : I → fst G)
      (indices : (v : fst L) → Σ[ i ∈ I ] value i ≡ fst pre v)
      (realize : (i : I) → Σ[ v ∈ fst L ] fst pre v ≡ value i)
      (unique : {i j : I} → value i ≡ value j → i ≡ j) where
      private
        abstract
          simplify : (v : fst L) (w : fst R) → Q.sum (fst c) v w ≡ fst pre v U.· fst c
          simplify v w = cong (fst pre v U.·_) (cong (fst c U.·_) (kill w) ∙ U.·IdR _)

      entry : I → Candidate
      entry i = value i U.· fst c , subst Q.B.K.Member
        (simplify v z ∙ cong (U._· fst c) (snd (realize i))) (Q.translate c v z)
        where
        v = fst (realize i)
        z = GroupStr.1g (snd R)

      private
        abstract
          covers : isSurjection entry
          covers y = T.map (λ { (v , w , e) → fst (indices v) , Σ≡Prop (λ _ → T.squash₁)
            (cong (U._· fst c) (snd (indices v)) ∙ sym (simplify v w) ∙ e) }) (Q.difference c y)

      chart : I ≃ Candidate
      chart = entry , isEmbedding×isSurjection→isEquiv
        (injEmbedding (isSetΣSndProp U.is-set (λ _ → T.squash₁))
          (λ e → unique (GroupTheory.·CancelR G (fst c) (cong fst e))) , covers)

module Residue where
  -- For a Toda bracket ending in a degree p, the p-torsion member
  -- is unique when the postcomposition ambiguity vanishes and the
  -- ambient exponent divides pN with N ≡ 1 mod p.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (Period)
  open import HigherStems.ScalarComposition using (degree)
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  import StemSeven.EtaPre as Pre
  import TodaCoset
  open IsGroupHom

  module At {m : ℕ} {C D : Pointed₀} (f : C →∙ D) (g : S₊∙ (suc m) →∙ C)
    (p j : ℕ) where
    N = suc (j · p)
    module Q = TodaCoset.For f g (degree m p)
    open Q using (G; R; pre; post)
    open Q.B.K using (Candidate; Member)
    private
      module A = GroupStr (snd G)
      u = Pre.With.At.by (degree m N) D
      scale : ℕ → fst G → fst G
      scale k x = pos k ℤ[ G ]· x
      abstract
        acts : (k : ℕ) (x : fst G) → fst (Pre.With.At.by (degree m k) D) x ≡ scale k x
        acts k = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree m k)

        sum : (x : fst G) → fst u x ≡ x A.· fst pre (scale j x)
        sum x = acts N x ∙ cong (x A.·_) (multiply G x j p
          ∙ cong (scale j) (sym (acts p x)) ∙ sym (homPresℤ· pre x (pos j)))

        kernel : (x : fst G) → isInKer u x → Q.Coset A.1g x
        kernel x t = T.∣ A.inv (scale j x) , GroupStr.1g (snd R) ,
          cong (fst pre (A.inv (scale j x)) A.·_) (A.·IdL _ ∙ pres1 (snd post)) ∙ A.·IdR _
            ∙ presinv (snd pre) _ ∙ cong A.inv (GroupTheory.·CancelL G x
              (sym (sum x) ∙ t ∙ sym (A.·InvR x))) ∙ GroupTheory.invInv G x ∣₁

        fixed : (x : fst G) → Period p G x → scale N x ≡ x
        fixed x t = cong (x A.·_) (multiply G x j p ∙ cong (scale j) t
          ∙ rUnitℤ· G (pos j)) ∙ A.·IdR _

    module Of (period : (x : fst G) → Period (p · N) G x)
      (kill : (v : fst R) → isInKer post v) (c : Candidate) where
      residue = scale N (fst c)
      private
        abstract
          on-pre : (x : fst G) → isInKer u (fst pre x)
          on-pre x = cong (fst u) (acts p x) ∙ homPresℤ· u x (pos p)
            ∙ cong (scale p) (acts N x) ∙ sym (multiply G x p N) ∙ period x

        module Read = Q.Read u on-pre (λ v → cong (fst u) (kill v) ∙ pres1 (snd u))
      abstract
        exact : (x : fst G) → Member x ≡ (scale N x ≡ residue)
        exact x = Read.exact T.∣ c ∣₁ kernel x ∙ cong₂ _≡_ (acts N x)
          (Read.computes T.∣ c ∣₁ c ∙ acts N (fst c))

        torsion : Period p G residue
        torsion = sym (multiply G (fst c) p N) ∙ period (fst c)

        member : Member residue
        member = subst (λ u → u) (sym (exact residue)) (fixed residue torsion)

        unique : (x : fst G) → Period p G x → Member x → x ≡ residue
        unique x t h = sym (fixed x t) ∙ subst (λ z → z) (exact x) h

module Action where
  -- For a Toda bracket ending in a degree map, every left
  -- annihilator of the first factor acts by a degree multiple
  -- of an adjacent bracket value. All choices remain truncated.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -π')
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HigherStems.ScalarComposition using (degree)
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  import NineSpectrumShuffle
  open IsGroupHom

  module At {ℓ n : ℕ} {B D : Pointed₀} (f : B →∙ D)
    (g : S₊∙ (suc ℓ) →∙ B) (h : S₊∙ (suc n) →∙ S₊∙ (suc ℓ))
    (m : ℕ) (conn : isConnected 3 (typ D)) where
    module J = NineSpectrumShuffle.At f g h (degree n m)
    G = π'Gr (suc n) D
    post = π'∘∙Hom (suc n) f

    abstract
      multiple : T.∥ J.L.Left ∥₁ → (x : J.R.Target) → J.R.InBracket x →
        T.∥ Σ[ v ∈ fst G ] J.L.InBracket v ×
          (pos m ℤ[ G ]· v ≡ -π' (suc n) (fst post x)) ∥₁
      multiple p x t = T.map2 (λ a → λ { (b , c , e) →
        J.L.value a b , T.∣ a , b , refl ∣₁ ,
        sym (suspended-source-degree n m (J.L.extension a ∘∙ J.L.coextension b))
          ∙ J.With.shuffle a b c conn ∙ cong (-π' (suc n)) (cong (fst post) e) }) p t

    module To {H : Group₀} (q : GroupHom G H)
      (period : (v : fst G) → J.L.InBracket v →
        pos m ℤ[ H ]· fst q v ≡ GroupStr.1g (snd H)) where
      private module U = GroupStr (snd H)
      abstract
        vanishes : T.∥ J.L.Left ∥₁ → (x : J.R.Target) → J.R.InBracket x →
          isInKer q (fst post x)
        vanishes p x t = T.rec (U.is-set _ _) (λ { (v , b , e) →
          sym (GroupTheory.invInv H (fst q (fst post x)))
          ∙ cong U.inv (sym (presinv (snd q) (fst post x)) ∙ cong (fst q) (sym e)
            ∙ homPresℤ· q v (pos m) ∙ period v b) ∙ GroupTheory.inv1g H }) (multiple p x t)
