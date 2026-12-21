{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesInvariant where

-- Exactness and precomposition for the first James attachment.

module Loop where
  -- A connecting homomorphism on maps of spheres. Using the actual
  -- loop-to-fibre map here fixes a convention compatible with suspension
  -- of right factors in all degrees.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
  open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.Susp using (toSuspPointed)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'Iso)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupHom; GroupIso→GroupHom; invGroupEquiv; GroupIso→GroupEquiv; compGroupEquiv)
  open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
  open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
  import StemSeven.EtaPre as P
  import AdditiveAdjunction as A
  import EtaAdjointBoundary as B

  module On {X Y : Pointed₀} (f : X →∙ Y) where
    module Q = π'LES f using (A→B; fib; fib→A)
    private
      module V = FiberSequence f using (inclusion; fiber-loop-iso)
      module D = π'LES V.inclusion using (fib; fib→A; Ker-A→B⊂Im-fib→A; Im-fib→A⊂Ker-A→B)
      module K = BoundaryFiber f using (canonical-equivalence; projection-square)
      β = boundary f
      module L = π'LES β using (A→B; fib→A; fib; Ker-A→B⊂Im-fib→A; Im-fib→A⊂Ker-A→B)

      -- The fibre of the projection is ΩY. Choose the basepoint
      -- witness so that its projection is precisely β.
      e : Ω Y ≃∙ D.fib
      fst e = isoToEquiv (invIso V.fiber-loop-iso)
      snd e = ΣPathP (snd β , refl)

      over : (fst , refl {x = pt Q.fib}) ∘∙ ≃∙map e ≡ β
      over = ΣPathP (refl , sym (rUnit (snd β)))

    module At (n : ℕ) where
      private
        a = A.On.At.adj X n
        b = A.On.At.adj Y n
        top = Q.A→B (suc n)
        down = GroupIso→GroupHom b
      δ : GroupHom (π'Gr (suc n) Y) (π'Gr n Q.fib)
      δ = compGroupHom down (L.A→B n)

      private
        pre = compGroupEquiv (π'Iso n K.canonical-equivalence) (invGroupEquiv (GroupIso→GroupEquiv a))
        post = compGroupEquiv (GroupIso→GroupEquiv b) (π'Iso n e)
        back = fst (fst pre)
        abstract
          square : (z : π' (suc n) L.fib) →
            fst down (fst top (back z)) ≡ fst (L.fib→A n) z
          square z = natural (back z)
            ∙ cong (fst (π'∘∙Hom n (Ω→ f))) (Iso.sec (fst a)
                (fst (fst (π'Iso n K.canonical-equivalence)) z))
            ∙ align z
            where
            natural : (w : π' (suc (suc n)) X) →
              fst down (fst top w) ≡ fst (π'∘∙Hom n (Ω→ f)) (Iso.fun (fst a) w)
            natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
              cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
                (funExt λ x → Ω→∘ f u (fst (toSuspPointed (S₊∙ (suc n))) x)))
            align : (w : π' (suc n) L.fib) →
              fst (π'∘∙Hom n (Ω→ f)) (fst (fst (π'Iso n K.canonical-equivalence)) w)
                ≡ fst (L.fib→A n) w
            align = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
              (sym (∘∙-assoc (Ω→ f) (≃∙map K.canonical-equivalence) u)
                ∙ cong (_∘∙ u) K.projection-square)

          projects : (y : π' (suc (suc n)) Y) →
            fst (D.fib→A n) (fst (fst post) y) ≡ fst δ y
          projects = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
            (sym (∘∙-assoc (fst , refl) (≃∙map e) (A.On.At.down Y n u))
              ∙ cong (_∘∙ A.On.At.down Y n u) over)

      abstract
        exact : (y : π' (suc (suc n)) Y) → isInKer δ y → isInIm top y
        exact y p = T.map (λ { (z , q) → back z , sym (Iso.ret (fst b) (fst top (back z)))
            ∙ cong (Iso.inv (fst b)) (square z ∙ q) ∙ Iso.ret (fst b) y })
          (L.Ker-A→B⊂Im-fib→A n (fst down y) p)

        killed : (x : π' (suc (suc n)) X) → isInKer δ (fst top x)
        killed x = L.Im-fib→A⊂Ker-A→B n _ T.∣ invEq (fst pre) x ,
          sym (square (invEq (fst pre) x)) ∙ cong (fst down) (cong (fst top) (secEq (fst pre) x)) ∣₁

        exact-next : (x : π' (suc n) Q.fib) → isInKer (Q.fib→A n) x → isInIm δ x
        exact-next x p = T.map (λ { (z , q) → invEq (fst post) z ,
          sym (projects (invEq (fst post) z)) ∙ cong (fst (D.fib→A n)) (secEq (fst post) z) ∙ q })
          (D.Ker-A→B⊂Im-fib→A n x p)

        zero : (y : π' (suc (suc n)) Y) → isInKer (Q.fib→A n) (fst δ y)
        zero y = D.Im-fib→A⊂Ker-A→B n _ T.∣ fst (fst post) y , projects y ∣₁

    abstract
      natural : {m n : ℕ} (u : S₊∙ (suc m) →∙ S₊∙ (suc n)) (y : π' (suc (suc (suc n))) Y) →
        fst (At.δ (suc m)) (ST.map (_∘∙ suspMap (suc m) (suspMap m u)) y)
          ≡ fst (P.With.At.by u Q.fib) (fst (At.δ (suc n)) y)
      natural {m} u y = cong (fst (L.A→B (suc m))) (B.With.down (suspMap m u) Y y)
        ∙ P.With.commute u β _

-- A James coordinate with the geometric boundary convention.
-- H(x ∘ E²u) = H(x) ∘ u, without changing either orientation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Data.Nat using (+-suc)
open import Cubical.Homotopy.Connected using (isConnectedFun≤)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (BijectionIso; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
import JamesSuspension as Suspension
import StemSeven.EtaPre as Pre
import StemSeven.JamesStage as Stage
open IsGroupHom


open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Foundations.Equiv using (_≃_)

-- Transport a boundary and its two exactness statements along
-- coordinates on the source and target. Keep the two sides separate
-- so that the coordinate calculation is independent of the spaces.
module Coordinates {V Y Z F : Group₀} (r : GroupEquiv V Y) (p : GroupEquiv Z F)
    (δ : GroupHom V F) where
  opaque
    H : GroupHom Y Z
    H = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv r))
      (compGroupHom δ (GroupEquiv→GroupHom (invGroupEquiv p)))

  opaque
    unfolding H
    computes : (y : fst Y) → fst H y ≡ invEq (fst p) (fst δ (invEq (fst r) y))
    computes y = refl

    value : (x : fst V) → fst (fst p) (fst H (fst (fst r) x)) ≡ fst δ x
    value x = secEq (fst p) _ ∙ cong (fst δ) (retEq (fst r) x)

  module Input {A : Group₀} (j : GroupHom A V) (E : GroupHom A Y)
      (triangle : (x : fst A) → fst (fst r) (fst j x) ≡ fst E x) where
    opaque
      unfolding H
      exact : ((v : fst V) → isInKer δ v → isInIm j v) →
        (y : fst Y) → isInKer H y → isInIm E y
      exact preimage y t = T.map (λ { (z , q) → z ,
        sym (triangle z) ∙ cong (fst (fst r)) q ∙ secEq (fst r) y })
        (preimage (invEq (fst r) y)
          (sym (secEq (fst p) _) ∙ cong (fst (fst p)) t ∙ pres1 (snd p)))

      suspends : ((x : fst A) → isInKer δ (fst j x)) →
        (x : fst A) → isInKer H (fst E x)
      suspends killed x = sym (retEq (fst p) _) ∙ cong (invEq (fst p))
        (cong (fst (fst p)) (cong (fst H) (sym (triangle x)))
          ∙ value (fst j x) ∙ killed x ∙ sym (pres1 (snd p))) ∙ retEq (fst p) _

  module Output {A : Group₀} (j : GroupHom F A) (P : GroupHom Z A)
      (triangle : (x : fst Z) → fst j (fst (fst p) x) ≡ fst P x) where
    opaque
      unfolding H
      killed : ((x : fst V) → isInKer j (fst δ x)) →
        (y : fst Y) → isInKer P (fst H y)
      killed zero y = sym (triangle (fst H y)) ∙ cong (fst j) (secEq (fst p) _)
        ∙ zero (invEq (fst r) y)

      exact : ((x : fst F) → isInKer j x → isInIm δ x) →
        (z : fst Z) → isInKer P z → isInIm H z
      exact preimage z t = T.map (λ { (v , q) → fst (fst r) v ,
        cong (invEq (fst p)) (cong (fst δ) (retEq (fst r) v) ∙ q) ∙ retEq (fst p) z })
        (preimage (fst (fst p) z) (triangle z ∙ t))

private
  abstract
    reverse-square : {X Y X′ Y′ : Type₀} (a : X ≃ Y) (b : X′ ≃ Y′)
      (f : X → X′) (g : Y → Y′) → ((x : X) → fst b (f x) ≡ g (fst a x)) →
      (y : Y) → invEq b (g y) ≡ f (invEq a y)
    reverse-square a b f g h y = cong (invEq b)
      (sym (cong g (secEq a y)) ∙ sym (h (invEq a y))) ∙ retEq b _

module James (r k : ℕ)
  (let n = suc k)
  (read-size : suc (suc n) + 2 ≤ 3 · Stage.At.d r)
  (rim-size : suc n + 2 ≤ Stage.At.t r) where
  module M = Stage.At r using (X; Y; stage; bottom; rim; rim-connected; read; s; module Q; module InDegree)
  module R = M.InDegree (suc n) using (realize; equiv; realize-bottom)
  E = suspMapπ'Hom {A = M.X} (suc n)
  V = π'Gr (suc n) M.stage
  Y = π'Gr (suc (suc n)) M.Y
  Z = π'Gr n (S₊∙ M.s)
  F = π'Gr n M.Q.fib
  post = π'∘∙Hom n M.rim
  private
    bij : BijectionIso Z F
    BijectionIso.fun bij = post
    BijectionIso.inj bij = post-injective n M.rim (isConnectedFun≤ _ _ _ rim-size M.rim-connected)
    BijectionIso.surj bij = post-surjective n M.rim
      (isConnectedFun≤ _ (suc n + 2) _ (1 , sym (+-suc (suc n) 1))
        (isConnectedFun≤ _ _ _ rim-size M.rim-connected))

  rim-equiv : GroupEquiv Z F
  rim-equiv = BijectionIsoToGroupEquiv bij
  read-equiv : GroupEquiv V Y
  read-equiv = R.equiv read-size

  module Previous = Suspension.Next r k using (attaching; module Previous)
  P = Previous.attaching
  module B = Loop.On.At M.bottom n using (δ; exact; killed; zero; exact-next)
  δ = B.δ
  module C = Coordinates read-equiv rim-equiv δ
  open C public using (H; value; computes)

  private
    module Input = C.Input (M.Q.A→B (suc n)) E R.realize-bottom
    module Output = C.Output (M.Q.fib→A n) P Previous.Previous.agrees

  exact = Input.exact B.exact
  suspends = Input.suspends B.killed
  killed = Output.killed B.zero
  exact-P = Output.exact B.exact-next

module With (r k : ℕ)
  (let n = suc k)
  (read-size : suc (suc n) + 2 ≤ 3 · Stage.At.d r)
  (rim-size : suc n + 2 ≤ Stage.At.t r)
  {m : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc k))
  (read-m : suc (suc (suc m)) + 2 ≤ 3 · Stage.At.d r)
  (rim-m : suc (suc m) + 2 ≤ Stage.At.t r) where
  module A = James r k read-size rim-size using (Y; H; computes; killed; V; read-equiv; rim-equiv; module R)
  module B = James r m read-m rim-m using (Y; H; computes; δ; exact; read-equiv; rim-equiv; module R)
  private
    module M = Stage.At r using (X; Y; stage; bottom; rim; rim-connected; read; s; module Q; module InDegree)
    u = suspMap m β
    v = suspMap (suc m) u
    w = suspMap (suc (suc m)) v

    abstract
      realizes : (x : fst A.V) →
        fst B.R.realize (ST.map (_∘∙ v) x) ≡ ST.map (_∘∙ w) (fst A.R.realize x)
      realizes = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
          , rUnit refl)
        ∙ cong (botᵣ {A = M.X} (suc (suc n)) (M.read ∘∙ f) ∘∙_) (Pre.With.to-normal v))

      read : (x : fst A.Y) →
        invEq (fst B.read-equiv) (ST.map (_∘∙ w) x) ≡ ST.map (_∘∙ v) (invEq (fst A.read-equiv) x)
      read = reverse-square (fst A.read-equiv) (fst B.read-equiv) (ST.map (_∘∙ v))
        (ST.map (_∘∙ w)) realizes

  opaque
    natural : (x : fst A.Y) →
      fst B.H (ST.map (_∘∙ w) x) ≡ ST.map (_∘∙ u) (fst A.H x)
    natural x = B.computes _ ∙ cong (invEq (fst B.rim-equiv))
      (cong (fst B.δ) (read x)
        ∙ Loop.On.natural M.bottom β (invEq (fst A.read-equiv) x))
      ∙ reverse-square (fst A.rim-equiv) (fst B.rim-equiv)
        (ST.map (_∘∙ u)) (ST.map (_∘∙ u)) (Pre.With.commute β M.rim) _
      ∙ cong (ST.map (_∘∙ u)) (sym (A.computes x))
