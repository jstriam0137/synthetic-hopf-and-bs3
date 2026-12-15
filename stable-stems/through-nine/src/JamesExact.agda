{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesExact where

-- A spherical model of the second James stage. The collapse gives an
-- explicit Hopf invariant in the metastable range, with precomposition
-- by any map on the source sphere visible on representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; fiber; idEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'Iso)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'; botᵣ)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInIm; isInKer; isSurjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; GroupEquiv→GroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
open import StemSeven.PairCollapse using (inc; collapse; module Under)
import StemSeven.JamesStage as Stage
import StemSeven.EtaPre as Pre
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

-- Excision with a pointed lift, adapted from ConeTestEta.Covariant.
module Cell (r : ℕ) {A : Pointed₀} (c : isConnected (suc (suc (suc r))) (typ A))
  (k : ℕ) (attaching : S₊∙ (suc (suc k)) →∙ A) where
  private
    s = suc (suc k)
    B = PointedArrow.Cofiber attaching
    f = PointedArrow.quotient attaching
    j = fst f
    e = Under.sphere (fst attaching)
    connected : isConnectedFun (suc s) j
    connected = inrConnected _ (λ _ → tt) (fst attaching)
      (isConnected→isConnectedFun _ (sphereConnected s))

    module BM = BlakersMassey□ (λ (_ : typ A) → tt) j (suc (suc r)) s
      (isConnected→isConnectedFun _ c) connected

    raise : (x : typ B) → fst e (P.inl tt) ≡ collapse x →
      Path (P.cofib j) (P.inl tt) (P.inr x)
    raise x p = sym (retEq e _) ∙ cong (invEq e)
      (p ∙ sym (Under.law (fst attaching) x)) ∙ retEq e _

  project : B →∙ S₊∙ (suc s)
  project = collapse , refl

  module At (n : ℕ) (range : suc (suc n) ≤ suc (suc r) + s) where
    private
      Image = isInIm (π'∘∙Hom n f)
    abstract
      -- A free lift gives a pointed factorization with a moving
      -- basepoint. Move the entire pair (point, path) in the fiber of j.
      via : (u : S₊∙ (suc n) →∙ B) (z : S₊ (suc n) → typ A) →
        ((x : S₊ (suc n)) → j (z x) ≡ fst u x) → Image ST.∣ u ∣₂
      via u z h = Tr.rec PT.squash₁ (λ p → PT.∣ subst Factor p start ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr' (suc k) 2 (connected (pt B)))
          (b , v ∙ snd u) (pt A , snd f)))
        where
        b : typ A
        b = z (ptSn (suc n))
        v : j b ≡ fst u (ptSn (suc n))
        v = h (ptSn (suc n))
        g : (typ A , b) →∙ B
        g = j , v ∙ snd u
        Factor : fiber j (pt B) → Type₀
        Factor (a , p) = Σ[ y ∈ π' (suc n) (typ A , a) ]
          (fst (π'∘∙Hom {A = typ A , a} {B = B} n (j , p)) y ≡ ST.∣ u ∣₂)
        z∙ : S₊∙ (suc n) →∙ (typ A , b)
        z∙ = z , refl
        match : g ∘∙ z∙ ≡ u
        match = ΣPathP (funExt h , (sym (lUnit (v ∙ snd u)) ◁ λ t → compPath-filler' v (snd u) (~ t)))
        start : Factor (b , v ∙ snd u)
        start = ST.∣ z∙ ∣₂ , cong ST.∣_∣₂ match

      factor : (u : S₊∙ (suc n) →∙ B) →
        ((x : S₊ (suc n)) → Path (P.cofib j) (P.inl tt) (P.inr (fst u x))) →
        Image ST.∣ u ∣₂
      factor u p = PT.rec PT.squash₁
        (λ h → via u (λ x → fst (h x)) (λ x → cong (snd ∘ fst) (snd (h x))))
        (Dim.sphere (suc n) (λ x → fiber BM.toPullback ((tt , fst u x) , p x))
          (λ x → isConnectedFun≤ _ _ _ range BM.isConnected-toPullback ((tt , fst u x) , p x)))

      recover : (u : S₊∙ (suc n) →∙ B) → project ∘∙ u ≡ const∙ _ _ → Image ∣ u ∣₂
      recover u null = Tr.rec PT.squash₁
        (λ p → factor u (λ x → raise (fst u x) (p ∙ sym (cong (λ h → fst h x) null))))
        (fst (isConnectedPath 1 (isConnectedSubtr' s 2 (sphereConnected (suc s)))
          (fst e (P.inl tt)) north))

      exact : (x : π' (suc n) B) → isInKer (π'∘∙Hom n project) x → Image x
      exact = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → PT.squash₁))) λ u p →
        PT.rec PT.squash₁ (recover u)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = project ∘∙ u} {b = const∙ _ _}) p)

module On (r : ℕ) where
  module M = Stage.At r
  open M public using (d; s; X; Y)

  private
    sphere = isoToEquiv (invIso (IsoSphereJoin (suc r) (suc r)))
    folded = fold⋁ ∘ M.J₂.W

  attach : S₊∙ s →∙ X
  attach = folded ∘ fst sphere , refl
  cf = PointedArrow.Cofiber attach
  bottom = PointedArrow.quotient attach
  module C = Cell r {A = X} (sphereConnected d) (r + suc r) attach
  open C public using (project)

  private
    module Equiv = Change.Construction (fst attach) folded sphere (idEquiv _) (λ _ → refl)
    change : cf ≃∙ M.stage
    change = Equiv.cofiberEquiv

  module Degree (n : ℕ) where
    private
      module R = M.InDegree n
      e = π'Iso n change

    realize : GroupHom (π'Gr n cf) (π'Gr (suc n) Y)
    realize = compGroupHom (GroupEquiv→GroupHom e) R.realize

    abstract
      onto : suc n + 1 ≤ 3 · d → isSurjective realize
      onto bound x = PT.map (λ { (v , p) → invEq (fst e) v ,
        cong (fst R.realize) (secEq (fst e) v) ∙ p }) (R.onto bound x)

      realizes : suc n + 2 ≤ 3 · d → isEquiv (fst realize)
      realizes bound = snd (fst (compGroupEquiv e (R.equiv bound)))

      mono : suc n + 2 ≤ 3 · d → isMono realize
      mono bound {x} {y} p = sym (retEq f x) ∙ cong (invEq f) p ∙ retEq f y
        where
        f : π' (suc n) cf ≃ π' (suc (suc n)) Y
        f = fst realize , realizes bound

      realize-bottom : (x : π' (suc n) X) →
        fst realize (fst (π'∘∙Hom n bottom) x) ≡ suspMapπ' n x
      realize-bottom x = adjust x ∙ R.realize-bottom x
        where
        adjust : (t : π' (suc n) X) → fst realize (fst (π'∘∙Hom n bottom) t) ≡
          fst R.realize (fst (M.Q.A→B n) t)
        adjust = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (Iso.fun (fst R.adj)) (cong ∣_∣₂
            (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      exact : suc (suc n) ≤ d + s → (x : fst (π'Gr n cf)) →
        isInKer (π'∘∙Hom n project) x → isInIm (π'∘∙Hom n bottom) x
      exact = C.At.exact n

    equivalence : suc n + 2 ≤ 3 · d → GroupEquiv (π'Gr n cf) (π'Gr (suc n) Y)
    equivalence bound = (fst realize , realizes bound) , snd realize

  abstract
    natural : (m n : ℕ) (f : S₊∙ (suc n) →∙ cf) (a : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
      fst (Degree.realize m) ∣ f ∘∙ a ∣₂ ≡
      ST.map (_∘∙ suspMap m a) (fst (Degree.realize n) ∣ f ∣₂)
    natural m n f a = cong ∣_∣₂ (ΣPathP (funExt eq , rUnit refl)
      ∙ cong (g f ∘∙_) (Pre.With.to-normal a))
      where
      g : {i : ℕ} → S₊∙ (suc i) →∙ cf → S₊∙ (suc (suc i)) →∙ Y
      g {i} h = botᵣ {A = X} (suc i) (M.read ∘∙ (≃∙map change ∘∙ h))
      eq : (x : S₊ (suc (suc m))) → fst (g (f ∘∙ a)) x ≡ fst (g f ∘∙ Pre.With.straight a) x
      eq north = refl
      eq south = refl
      eq (merid x i) = refl
