{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoFiltration where

-- The four-layer Adams filtration of the cone of a lift of σ.
import RelativeAdams
import RhoCertificates

module Residue where
  -- The only positive term omitted by the contraction of the
  -- augmentation is Sq⁸. Its coefficient is tested on σ.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Bool using (Bool; true; Bool→Type×; _and_)
  open import Cubical.Data.Nat using (ℕ; suc; zero)
  open import Cubical.Data.Nat.Order
  open import Cubical.Data.List using ([]; _∷_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
  open import SteenrodChains
  open import SteenrodBasisCoverage
  open import BinaryChainEvaluation
  open import AdamsContraction using (Family; module Maps)
  open RhoCertificates.Relative
  open RhoCertificates.RelativeCheck using (module C0; h0)
  open IsGroupHom
  open Family

  top = 0 # (8 ∷ [])

  module At (u : ℕ) (positive : 0 < u) (bound : u ≤ 19)
    (Y : Family P0 u) (Z : Family P1 u) (g : AbGroupHom (group Z) (group Y))
    (b : Maps.Realizes Z Y R1 g) (mid : Generate Y) (next : Extend Y) where
    private
      module V = G Y
      split = next (group Z) (two Z) (λ t → read Z (h0 t))
      q = fst split
      s : AbGroupHom (group Y) (group Y)
      s = addGroupHom (group Y) (group Y) idGroupHom (compGroupHom q g)
      z = term Y top

    Span : fst (group Y) → Type
    Span x = T.∥ (x ≡ V.0g) ⊎ ((u ≡ 8) × (x ≡ z)) ∥₁

    private
      plus : (x y : fst (group Y)) → Span x → Span y → Span (x V.+ y)
      plus x y = T.rec2 T.squash₁ λ where
        (inl p) (inl r) → T.∣ inl (cong₂ V._+_ p r ∙ V.+IdL _) ∣₁
        (inl p) (inr (j , r)) → T.∣ inr (j , cong₂ V._+_ p r ∙ V.+IdL _) ∣₁
        (inr (j , p)) (inl r) → T.∣ inr (j , cong₂ V._+_ p r ∙ V.+IdR _) ∣₁
        (inr (j , p)) (inr (k , r)) → T.∣ inl (cong₂ V._+_ p r ∙ two Y z) ∣₁

      regular : (t : Key) → Basic P0 u t → True (C0.Strand.test t) → Span (fst s (term Y t))
      regular (i # w) v c = T.∣ inl (cong (term Y t V.+_) image
        ∙ Sum.Parity.cancel (group Y) (two Y) (term Y) l (snd tests)) ∣₁
        where
        t = i # w
        chunk = h0 t
        l = t ∷ apply (column R1) chunk
        ok = Bool→Type× (all (good P1 (weight P0 t)) chunk) (isEmpty (parity l)) (snd
          (Bool→Type× true (all (good P1 (weight P0 t)) chunk and isEmpty (parity l)) c))
        tests = subst (λ r → True (all (good P1 r) chunk) × True (isEmpty (parity l)))
          (snd (fst v)) ok
        image : fst g (fst q (term Y t)) ≡ read Y (apply (column R1) chunk)
        image = cong (fst g) (snd split t v)
          ∙ columns g (term Z) (term Y) (column R1) (good P1 u)
            (λ i w → b i (valid P1 u i w)) chunk (fst tests)

      examine : (t : Key) → Basic P0 u t → True (C0.positive t) → Span (fst s (term Y t))
      examine (suc i # w) ((v , e) , a) c = Empty.rec (¬-<-zero (pred-≤-pred v))
      examine (zero # []) ((v , e) , a) c = Empty.rec (¬-<-zero (subst (0 <_) (sym e) positive))
      examine (zero # (8 ∷ [])) v c = T.∣ inr (sym (snd (fst v)) ,
        cong (z V.+_) (cong (fst g) (snd split top v) ∙ pres1 (snd g)) ∙ V.+IdR _) ∣₁
      examine (zero # (8 ∷ a ∷ w)) v c = regular (zero # (8 ∷ a ∷ w)) v c
      examine t@(zero # (0 ∷ w)) v c = regular t v c
      examine t@(zero # (1 ∷ w)) v c = regular t v c
      examine t@(zero # (2 ∷ w)) v c = regular t v c
      examine t@(zero # (3 ∷ w)) v c = regular t v c
      examine t@(zero # (4 ∷ w)) v c = regular t v c
      examine t@(zero # (5 ∷ w)) v c = regular t v c
      examine t@(zero # (6 ∷ w)) v c = regular t v c
      examine t@(zero # (7 ∷ w)) v c = regular t v c
      examine t@(zero # ((suc (suc (suc (suc (suc (suc (suc (suc (suc i))))))))) ∷ w)) v c = regular t v c

    section = q

    abstract
      residue : (x : fst (group Y)) → Span (x V.+ fst g (fst section x))
      residue = mid (λ x → Span (fst s x)) (λ _ → T.squash₁)
        T.∣ inl (pres1 (snd s)) ∣₁
        (λ x y a b → subst Span (sym (pres· (snd s) x y)) (plus (fst s x) (fst s y) a b))
        (λ t h → examine t h (covers P0 19 C0.positive (holds C0.contract) u bound t h))

module Augmentation where
  -- The first Adams stage at S⁴⁶ with the five observations which
  -- extend across the cone of a lift of σ. In degree 53 the missing
  -- line is precisely the observation belonging to Sq⁸.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.Data.Empty as Empty
  open import Cubical.Data.List using ([]; _∷_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import SteenrodChains hiding (choose)
  open import SteenrodBasisCoverage
  open RhoCertificates.Relative
  open RhoCertificates.RelativeCheck using (module C0; h0)
  open import AdamsStage
  open import AdamsTerms using (H)
  open import StableAugmentation using (module Origin)
  import HopfInvariantOne.Geometry.SphereInitialEMStage as I
  import AdamsAdvance as Proof
  import AdamsObservation as Obs
  import AdamsContraction

  import StableTower
  open IsGroupHom
  open ST using (∣_∣₂)

  private
    module A = Origin.B
    module C = Proof.Certificate 32 P0 P0 P1 R0 R1 C0.start h0

  module B = Obs.Build 44 32 (11 , refl) P0 P1 R1 tt (C.grades (holds C0.cycles))
    Origin.X Origin.o Origin.ready
  module E = Origin.B.E

  bound : {n : ℕ} → n ≤ 19 → n ≤ 32
  bound h = ≤-trans h (13 , refl)
  X = B.Y
  private
    clear : B.Cycles
    clear (0 , tt) = I.Initial.other-degree 45 46 (λ q → <→≢ (0 , refl) (sym q)) _
    clear (1 , tt) = I.Initial.other-degree 45 47 (λ q → <→≢ (1 , refl) (sym q)) _
    clear (2 , tt) = I.Initial.other-degree 45 49 (λ q → <→≢ (3 , refl) (sym q)) _
    clear (3 , tt) = I.Initial.other-degree 45 57 (λ q → <→≢ (11 , refl) (sym q)) _
    clear (4 , tt) = I.Initial.other-degree 45 61 (λ q → <→≢ (15 , refl) (sym q)) _
    clear (suc (suc (suc (suc (suc _)))) , ())

  abstract
    exists : T.∥ B.Realization ∥₁
    exists = B.realize clear

  mark : (u : ℕ) → fst (H E.L (46 + u))
  mark u = AdamsContraction.Family.term (E.strand u) Residue.top

  module Source (t : StableTower.T₁) where
    o = fst (snd (StableTower.x₁ t))
    abstract
      eight : (h : 8 ≤ 32) → fst (B.δ 8 h) ∣ o (3 , tt) ∣₂ ≡ mark 8
      eight h = cong (λ j → fst (B.δ 8 j) ∣ o (3 , tt) ∣₂)
        (isProp≤ h (24 , refl)) ∙ snd (snd t (3 , tt))
        ∙ AbGroupStr.+IdR (snd (H E.L 54)) (mark 8)

      sixteen : (v : B.Realization) → ∣ fst (v (4 , tt)) ∣₂ ≡ ∣ o (4 , tt) ∣₂
      sixteen v = isInjective→isMono (B.δ 16 (16 , refl)) (B.mono 16 (16 , refl))
        (snd (v (4 , tt)) ∙ sym (snd (snd t (4 , tt))))

  module At (v : B.Realization) where
    module L = B.Chosen v
    module N = State P1 44 X L.observations using (module S; read)
    module F = L.M

    module AtDegree (u : ℕ) (p : 0 < u) (h : u ≤ 19) where
      b = bound h
      module A₀ = E.AtDegree.InRange u (sub {b = 45} {D = 19} (25 , refl) u h) using (extend; generate)
      module V = AbGroupStr (snd (H E.L (46 + u)))
      module R = Residue.At u p h (E.strand u) (B.B.strand u) (F.map u b)
        (L.Real.realizes u b) A₀.generate A₀.extend
      pick : fst (H X (45 + u)) → fst (H B.B.L (45 + u))
      pick x = fst R.section (fst (B.δ u b) x)

      abstract
        choose : (x : fst (H X (45 + u))) →
          (u ≡ 8 → (y : fst (H B.B.L (45 + u))) →
            fst (B.δ u b) x V.+ fst (F.map u b) y ≡ mark u → Empty.⊥) →
          fst (N.read u) (pick x) ≡ x
        choose x missing = T.rec (ST.squash₂ _ _) (λ where
          (inl e) → isInjective→isMono (B.δ u b) (B.mono u b)
            (sym (V.+IdL _) ∙ cong (V._+ fst (F.map u b) (pick x)) (sym (AdamsContraction.Family.two (E.strand u) z))
              ∙ sym (V.+Assoc _ _ _) ∙ cong (z V.+_) e ∙ V.+IdR z)
          (inr (j , e)) → Empty.rec (missing j (pick x) e)) (R.residue z)
          where
          z : fst (H E.L (46 + u))
          z = fst (B.δ u b) x

module Attachment where
  -- A class hitting the 53-cell makes restriction from the cone
  -- injective. This is the cohomological input for relative detection.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; discreteℕ)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Relation.Nullary using (¬_; yes; no)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import HopfInvariantOne.Geometry.SphereInitialEMStage as I
  open import FiniteApproximations using (FiniteType; pushout; point)
  open import FiniteTowerSpaces using (sphere)
  open import AdamsAugmentation using (module TwoValues)
  open IsGroupHom

  module At {X : Pointed₀} (u : S₊∙ 53 →∙ X) (a : coHomRed 53 ℤ/2 X)
    (nz : ¬ (coHomFun∙ 53 u a ≡ 0ₕ∙ 53)) where
    module C = PointedArrow u
    module S = TwoValues 53
    private
      abstract
        hit : coHomFun∙ 53 u a ≡ S.S.generator
        hit = choose (S.cases (coHomFun∙ 53 u a))
          where
          choose : (coHomFun∙ 53 u a ≡ 0ₕ∙ 53) ⊎ (coHomFun∙ 53 u a ≡ S.S.generator) →
            coHomFun∙ 53 u a ≡ S.S.generator
          choose (inl p) = Empty.rec (nz p)
          choose (inr p) = p

        top : (x : coHomRed 53 ℤ/2 (S₊∙ 53)) → isInIm (coHomHom∙ 53 u) x
        top x = choose (S.cases x)
          where
          choose : (x ≡ 0ₕ∙ 53) ⊎ (x ≡ S.S.generator) → isInIm (coHomHom∙ 53 u) x
          choose (inl p) = T.∣ 0ₕ∙ _ , pres1 (snd (coHomHom∙ {G = ℤ/2} _ u)) ∙ sym p ∣₁
          choose (inr p) = T.∣ a , hit ∙ sym p ∣₁

      onto : (d : ℕ) (x : coHomRed (suc d) ℤ/2 (S₊∙ 53)) → isInIm (coHomHom∙ (suc d) u) x
      onto d x with discreteℕ d 52
      ... | yes p = subst (λ i → (z : coHomRed (suc i) ℤ/2 (S₊∙ 53)) →
          isInIm (coHomHom∙ (suc i) u) z) (sym p) top x
      ... | no p = T.∣ 0ₕ∙ _ , pres1 (snd (coHomHom∙ {G = ℤ/2} _ u))
        ∙ sym (I.Initial.other-degree 52 d (λ q → p (cong Cubical.Data.Nat.predℕ q)) x) ∣₁

    abstract
      mono : (d : ℕ) → isInjective (coHomHom∙ {G = ℤ/2} (2 + d) C.quotient)
      mono d x e = T.rec (ST.squash₂ _ _) (λ { (v , r) → sym r
        ∙ L.image-restriction-kernel-connecting v (onto d v) })
        (L.kernel-quotient-image-connecting x e)
        where module L = LES.Sequence u ℤ/2 (suc d)

      connected : isConnected 46 (typ X) → isConnected 46 (typ C.Cofiber)
      connected c = isConnectedCofib 44 {f = fst u}
        (isConnectedFunCancel' (fst u) (λ _ → tt) 45
          (isConnected→isConnectedFun 46 c)
          (isConnected→isConnectedFun 45 (isConnectedSubtr 45 9 (sphereConnected 53))))

      finite : FiniteType (typ X) → FiniteType (typ C.Cofiber)
      finite f n = pushout (λ _ → tt) (fst u) (sphere 53 n) T.∣ point ∣₁ (f n)

module FirstLayer where
  -- The first relative Adams stage on the cone of a lift of σ.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import SteenrodChains hiding (choose)
  open import SteenrodBasisCoverage
  open RhoCertificates.Relative
  open import AdamsStage
  open import AdamsTerms using (H)
  open import StableAugmentation using (module Origin)
  import HopfInvariantOne.Geometry.SphereInitialEMStage as I
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open Augmentation using (module B; module E; bound; X; mark)
  import StableTower as U
  import FreeSteenrodLayer
  open IsGroupHom
  open ST using (∣_∣₂)

  module For (t : U.T₁) (u : S₊∙ 53 →∙ X) (nz : ¬ (coHomFun∙ 53 u
      ∣ Augmentation.Source.o t (3 , tt) ∣₂ ≡ 0ₕ∙ 53)) where
    module A = Attachment.At u ∣ Augmentation.Source.o t (3 , tt) ∣₂ nz
    open A.C using (Cofiber; quotient)
    module S = Augmentation.Source t
    module On (v : B.Realization) where
      module L = Augmentation.At v
      module M = L.N

      module D₁ = FreeSteenrodLayer.Layer P1 44 using (module AtDegree)

      Null : B.B.Idx → Type
      Null i = L.L.observations i ∘∙ u ≡ const∙ _ _

      private
        absent : (i : B.B.Idx) → ¬ (45 + shift P1 (fst i) ≡ 53)
        absent (0 , tt) = <→≢ (6 , refl)
        absent (1 , tt) = <→≢ (5 , refl)
        absent (2 , tt) = <→≢ (3 , refl)
        absent (3 , tt) = λ p → <→≢ (3 , refl) (sym p)
        absent (4 , tt) = λ p → <→≢ (7 , refl) (sym p)
        absent (suc (suc (suc (suc (suc _)))) , ())

      abstract
        exists : T.∥ ((i : B.B.Idx) → Null i) ∥₁
        exists = finite-choice Null λ i → Iso.fun ST.PathIdTrunc₀Iso
          (I.Initial.other-degree 52 (44 + shift P1 (fst i)) (absent i)
            ∣ L.L.observations i ∘∙ u ∣₂)

      module Over (a : (i : B.B.Idx) → Null i) where
        o : Spots P1 44 Cofiber
        o i = A.C.specified-extension (L.L.observations i) (a i)
        module N = State P1 44 Cofiber o using (module From; module S; Ready; read)
        module P = N.From P0 R1 using (Presented)
        j = quotient
        pull : (d : ℕ) → AbGroupHom (H Cofiber (45 + d)) (H X (45 + d))
        pull = λ d → coHomHom∙ {G = ℤ/2} (45 + d) j

        abstract
          triangle : (d : ℕ) (x : fst (H B.B.L (45 + d))) →
            fst (pull d) (fst (N.read d) x) ≡ fst (M.read d) x
          triangle d x = Exact.Functor.compose ℤ/2 (45 + d) j N.S.q x
            ∙ Exact.Functor.homotopy ℤ/2 (45 + d) (N.S.q ∘∙ j) M.S.q (λ _ → refl) x

          sixteen : coHomFun∙ 61 j ∣ o (4 , tt) ∣₂ ≡ ∣ S.o (4 , tt) ∣₂
          sixteen = cong ∣_∣₂ (A.C.specified-extension-codomain _ (a (4 , tt))) ∙ S.sixteen v

          presented : P.Presented 19
          presented d p h = fst (L.L.presented d p (bound h)) , fst (snd (L.L.presented d p (bound h))) , λ z →
            (λ e → fst (snd (snd (L.L.presented d p (bound h))) z)
              (sym (triangle d z) ∙ cong (fst (pull d)) e ∙ pres1 (snd (pull d)))) ,
            (λ e → A.mono (43 + d) _ (triangle d z
              ∙ snd (snd (snd (L.L.presented d p (bound h))) z) e))

        private
          module AtDegree (d : ℕ) (h : d ≤ 19) where
            module V = AbGroupStr (snd (H E.L (46 + d)))
            module W = AbGroupStr (snd (H Cofiber (45 + d)))
            δ = B.δ d (bound h)
            restrict = compGroupHom (pull d) δ

          abstract
            missing-eight : (h : 8 ≤ 19) (z : fst (H Cofiber 53)) →
              fst (AtDegree.restrict 8 h) z ≡ mark 8 → Empty.⊥
            missing-eight h z e = nz (cong (coHomFun∙ 53 u)
              (isInjective→isMono (B.δ 8 (bound h)) (B.mono 8 (bound h))
                (S.eight (bound h) ∙ sym e)) ∙ Exact.Exact.composite-zero u ℤ/2 53 z)

            missing : (d : ℕ) (h : d ≤ 19) → d ≡ 8 → (z : fst (H Cofiber (45 + d))) →
              fst (AtDegree.restrict d h) z ≡ mark d → Empty.⊥
            missing d h q = subst (λ u → (k : u ≤ 19) (z : fst (H Cofiber (45 + u))) →
                fst (AtDegree.restrict u k) z ≡ mark u → Empty.⊥)
              (sym q) missing-eight h

            full : (d : ℕ) → d ≤ 19 → isSurjective (N.read d)
            full zero h z = T.∣ 0ₕ∙ _ , pres1 (snd (N.read 0)) ∙ sym (A.mono 43 z
              (B.mono 0 zero-≤ (fst (pull 0) z) (snd (snd (snd Origin.ready)) _
                (B.R.kernel 0 zero-≤ (fst (pull 0) z))))) ∣₁
            full (suc d) h z = T.∣ y , isInjective→isMono (pull n) (A.mono (43 + n))
              (triangle n y ∙ Q.choose x (λ j w e → missing n h j (z W.+ fst (N.read n) w)
                (pres· (snd restrict) z _ ∙ cong (fst δ x V.+_) (cong (fst δ) (triangle n w)) ∙ e))) ∣₁
              where
              n : ℕ
              n = suc d
              open AtDegree n h
              module Q = L.AtDegree n zero-<suc h
              x : fst (H X (45 + n))
              x = fst (pull n) z
              y : fst (H B.B.L (45 + n))
              y = Q.pick x

            bottom : isInjective (N.read 0)
            bottom z p = D₁.AtDegree.InRange.generate zero (43 , refl)
              (λ t → t ≡ 0ₕ∙ _) (λ _ → ST.squash₂ _ _) refl
              (λ x y a b → cong₂ G._+_ a b ∙ G.+IdL _)
              (λ { (i # w) ((t , e) , a) → Empty.rec (¬-<-zero
                (subst (0 <_) e (<≤-trans (Tests.low P1 19 tt i t) ≤SumLeft))) }) z
              where
              module G = AbGroupStr (snd (H B.B.L 45))

        ready : N.Ready 19
        ready = A.connected B.connected , A.finite B.finite , full , bottom

module Layers where
  -- Three more Adams layers above the relative augmentation.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Bool using (true)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  open import AdamsExtension using (Stage; module Extend)
  open RhoCertificates.Relative
  open import SteenrodBasisCoverage using (holds)
  import AdamsAdvance as Proof
  open RhoCertificates.RelativeCheck
  open import Cubical.Foundations.Pointed
  open import BinaryTowerLES using (module Observation)
  import TowerCoordinates as Coordinates
  import ObservationExact as Exact

  Start = Stage 19 44 P0 P1 R1

  module Step₂ = Extend 19 43 P0 P1 P2 R1 R2 h0 h1
    tt (holds C1.cycles) (Proof.Certificate.by-check 19 P0 P1 P2 R1 R2 h0 h1 C1.contract)
    (25 , refl) (24 , refl) (23 , refl) using (Choice; exists; next; module M)

  T₂ : Start → Type
  T₂ = Step₂.Choice

  x₂ : (x : Start) → T₂ x → Stage 19 43 P1 P2 R2
  x₂ = Step₂.next

  exists₂ : (x : Start) → T.∥ T₂ x ∥₁
  exists₂ = Step₂.exists

  module Step₃ = Extend 19 42 P1 P2 P3 R2 R3 h1 h2
    tt (holds C2.cycles) (Proof.Certificate.by-check 19 P1 P2 P3 R2 R3 h1 h2 C2.contract)
    (24 , refl) (23 , refl) (22 , refl) using (Choice; exists; next; module M)

  T₃ : Start → Type
  T₃ x = Σ[ t ∈ T₂ x ] Step₃.Choice (x₂ x t)

  x₃ : (x : Start) → T₃ x → Stage 19 42 P2 P3 R3
  x₃ x t = Step₃.next (x₂ x (fst t)) (snd t)

  abstract
    exists₃ : (x : Start) → T.∥ T₃ x ∥₁
    exists₃ x = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₃.exists (x₂ x t))) (exists₂ x)

  module Step₄ = Extend 19 41 P2 P3 P4 R3 R4 h2 h3
    tt (holds C3.cycles) (Proof.Certificate.by-check 19 P2 P3 P4 R3 R4 h2 h3 C3.contract)
    (23 , refl) (22 , refl) (21 , refl) using (Choice; exists; next; module M)

  T₄ : Start → Type
  T₄ x = Σ[ t ∈ T₃ x ] Step₄.Choice (x₃ x t)

  x₄ : (x : Start) → T₄ x → Stage 19 41 P3 P4 R4
  x₄ x t = Step₄.next (x₃ x (fst t)) (snd t)

  abstract
    exists₄ : (x : Start) → T.∥ T₄ x ∥₁
    exists₄ x = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₄.exists (x₃ x t))) (exists₃ x)

  module Over (x : Start) (t₄ : T₄ x) where
    t₃ : T₃ x
    t₃ = fst t₄
    t₂ : T₂ x
    t₂ = fst t₃

    X₁ : Pointed₀
    X₁ = fst x
    o₁ = fst (snd x)
    module B₁ = Observation P1 44 X₁ o₁
    module C₁ = Coordinates.At P1 44 X₁ o₁
    module D₁ = Exact.At P1 44 X₁ o₁

    X₂ : Pointed₀
    X₂ = fst (x₂ x t₂)
    o₂ = fst (snd (x₂ x t₂))
    module B₂ = Observation P2 43 X₂ o₂
    module C₂ = Coordinates.At P2 43 X₂ o₂
    module D₂ = Exact.At P2 43 X₂ o₂
    module R₂′ = Step₂.M.B x using (incidence; boundary)

    X₃ : Pointed₀
    X₃ = fst (x₃ x t₃)
    o₃ = fst (snd (x₃ x t₃))
    module B₃ = Observation P3 42 X₃ o₃
    module C₃ = Coordinates.At P3 42 X₃ o₃
    module D₃ = Exact.At P3 42 X₃ o₃
    module R₃′ = Step₃.M.B (x₂ x t₂) using (incidence; boundary)

    X₄ : Pointed₀
    X₄ = fst (x₄ x t₄)
    o₄ = fst (snd (x₄ x t₄))
    module B₄ = Observation P4 41 X₄ o₄
    module C₄ = Coordinates.At P4 41 X₄ o₄
    module D₄ = Exact.At P4 41 X₄ o₄
    module R₄′ = Step₄.M.B (x₃ x t₃) using (incidence; boundary)

module Doubling where
  -- The Sq¹ terms along the degree-61 observations, and the
  -- vanishing of the same observations on spherical boundaries.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.List using ([]; _∷_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer; isSurjective)
  open import BinaryTowerLES using (V)
  open import SteenrodChains using (Key; _#_; Chain)
  open import FreeSteenrodLayer using (module Layer)
  open import AdamsDoubleReadout using (module At)
  import TowerDoubleLift as Track
  import TwoCellOperations as Cell
  import FirstSquare as One
  import SphericalBoundary
  import RestrictRow
  open RhoCertificates.Relative
  open Layers using (Start; T₄) renaming (module Over to Tower)

  private
    module A = At 59 using (S; Hit; Reads; twice)
    module H = Track.At 59 using (Step)
    tail : Chain → Chain
    tail [] = []
    tail (_ ∷ z) = z
    module E₁ = Layer P1 44 using (fundamental; Idx)
    i₁ : E₁.Idx
    i₁ = 4 , tt
    module E₂ = Layer P2 43 using (fundamental; Idx)
    i₂ : E₂.Idx
    i₂ = 6 , tt
    module E₃ = Layer P3 42 using (fundamental; Idx)
    i₃ : E₃.Idx
    i₃ = 4 , tt
    module E₄ = Layer P4 41 using (fundamental; Idx)
    i₄ : E₄.Idx
    i₄ = 4 , tt

  module Over (x : Start) (t : T₄ x) where
    open Tower x t
    a₁ = ST.∣ o₁ i₁ ∣₂
    module L₁ = C₁.Axis i₁
    a₂ = ST.∣ o₂ i₂ ∣₂
    module L₂ = C₂.Axis i₂
    a₃ = ST.∣ o₃ i₃ ∣₂
    module L₃ = C₃.Axis i₃
    a₄ = ST.∣ o₄ i₄ ∣₂
    module L₄ = C₄.Axis i₄ using (r)

    private
      module M₁ = Track.Coordinate P1 43 X₁ o₁ i₁ using (step)
      module M₂ = Track.Coordinate P2 42 X₂ o₂ i₂ using (step)
      module M₃ = Track.Coordinate P3 41 X₃ o₃ i₃ using (step)

    abstract
      step₁ : H.Step {X₁} {X₂} (B₁.proj 60) a₁ a₂
      step₁ = M₁.step a₂ (R₂′.boundary i₂) (R₂′.incidence t₂ i₂) λ z →
        Cell.AtLayer.Along.leading P1 43 17 A.twice z (4 # (1 ∷ [])) (tail (R2 6)) tt
          ∙ One.natural z 61 (E₁.fundamental 4)

      step₂ : H.Step {X₂} {X₃} (B₂.proj 60) a₂ a₃
      step₂ = M₂.step a₃ (R₃′.boundary i₃) (R₃′.incidence (snd t₃) i₃) λ z →
        Cell.AtLayer.Along.leading P2 42 18 A.twice z (6 # (1 ∷ [])) (tail (R3 4)) tt
          ∙ One.natural z 61 (E₂.fundamental 6)

      step₃ : H.Step {X₃} {X₄} (B₃.proj 60) a₃ a₄
      step₃ = M₃.step a₄ (R₄′.boundary i₄) (R₄′.incidence (snd t) i₄) λ z →
        Cell.AtLayer.Along.leading P3 41 19 A.twice z (4 # (1 ∷ [])) (tail (R4 4)) tt
          ∙ One.natural z 61 (E₃.fundamental 4)

      invisible₄ : (x : π' 61 X₄) → isInKer (B₃.proj 60) x → isInKer L₄.r x
      invisible₄ = SphericalBoundary.At.on-kernel 60 B₃.S.q a₄ (R₄′.boundary i₄)
        (R₄′.incidence (snd t) i₄)
        (RestrictRow.AtLayer.on-sphere P3 41 19 (R4 4) tt)

module Comparison where
  -- Compare the sphere and relative filtrations above filtration one.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Unit using (tt)
  open import StableTower
  open import TowerEstimate using (Tower; step; end)
  import StableTimeline
  import StableProfiles as P
  module Q = RhoCertificates.Relative using (P1; P2; P3; P4)
  module Stage = RelativeAdams.StageMap using (module Over)

  module Over (t : T₁₂) (x : Layers.Start) (u : Layers.T₄ x) where
    module A = StableTimeline.Over t
    module B = Layers.Over x u
    module C = RelativeAdams.TowerMap.At 60

    private
      module D₄ = C.Across P.P4 41 A.X₄ A.o₄ Q.P4 41 B.X₄ B.o₄ using (extend)
      module L₄ = Stage.Over.Same P.P4 41 A.X₄ A.o₄ 32
        (fst (snd (snd (x₄ A.t₄)))) Q.P4 B.X₄ B.o₄ using (module Along; inside)
      s₄ : Tower A.X₄
      s₄ = step P.P4 41 A.o₄ end
      r₄ : Tower B.X₄
      r₄ = step Q.P4 41 B.o₄ end

      module D₃ = C.Across P.P3 42 A.X₃ A.o₃ Q.P3 42 B.X₃ B.o₃ using (extend)
      module L₃ = Stage.Over.Same P.P3 42 A.X₃ A.o₃ 32
        (fst (snd (snd (x₃ A.t₃)))) Q.P3 B.X₃ B.o₃ using (module Along; inside)
      s₃ : Tower A.X₃
      s₃ = step P.P3 42 A.o₃ s₄
      r₃ : Tower B.X₃
      r₃ = step Q.P3 42 B.o₃ r₄

      module D₂ = C.Across P.P2 43 A.X₂ A.o₂ Q.P2 43 B.X₂ B.o₂ using (extend)
      module L₂ = Stage.Over.Same P.P2 43 A.X₂ A.o₂ 32
        (fst (snd (snd (x₂ A.t₂)))) Q.P2 B.X₂ B.o₂ using (module Along; inside)
      s₂ : Tower A.X₂
      s₂ = step P.P2 43 A.o₂ s₃
      r₂ : Tower B.X₂
      r₂ = step Q.P2 43 B.o₂ r₃

      module D₁ = C.Across P.P1 44 A.X₁ A.o₁ Q.P1 44 B.X₁ B.o₁ using (extend)
      module L₁ = Stage.Over.Same P.P1 44 A.X₁ A.o₁ 32
        (fst (snd (snd (x₁ A.t₁)))) Q.P1 B.X₁ B.o₁ using (module Along; inside)
      s₁ : Tower A.X₁
      s₁ = step P.P1 44 A.o₁ s₂
      r₁ : Tower B.X₁
      r₁ = step Q.P1 44 B.o₁ r₂

    abstract
      carry : C.Carries s₁ r₁
      carry = D₁.extend (λ j → L₁.Along.lift j (L₁.inside tt))
        (D₂.extend (λ j → L₂.Along.lift j (L₂.inside tt))
          (D₃.extend (λ j → L₃.Along.lift j (L₃.inside tt))
            (D₄.extend (λ j → L₄.Along.lift j (L₄.inside tt)) C.terminal)))
