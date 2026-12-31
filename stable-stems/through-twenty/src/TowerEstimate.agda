{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerEstimate where

-- Count classes through any finite sequence of elementary layers.
-- When the degree below the pair is empty throughout the tower,
-- a lower observation accounts for a factor of two in the bound.

open import Cubical.Foundations.Pointed
open import SteenrodChains using (Profile)

private module BinaryLayerStep where
  -- The estimate contributed by one finite Adams layer. Lower cells
  -- consume labels when the lower observation map is onto.

  open import Cubical.Foundations.Prelude
  open import BinaryTowerLES using (V)

  private module LayerAxis where
    -- An explicit nonzero class for each matching layer coordinate.
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Fin.Properties using (discreteFin; isSetFin)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (yes; no; ¬_; Dec)
    import Cubical.Data.Empty as Empty
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import HopfInvariantOne.Geometry.FiniteEMTower using (evaluation)
    import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
    open import FreeSteenrodLayer using (module Layer)
    open IsGroupHom

    module At (P : Profile) (b : ℕ) (j : Layer.Idx P b) where
      private
        module E = Layer P b using (L; coordinates; Idx; at; m; factors)
        k = E.m j
        module S = Sphere.Top (suc k)
        G = V k E.L
        Maps : E.Idx → Type
        Maps i = S.S →∙ E.factors i
        choose : (i : E.Idx) → Dec (j ≡ i) → Maps i
        choose i (yes p) = subst Maps p S.gen
        choose i (no _) = const∙ _ _
        coords : (i : E.Idx) → Maps i
        coords i = choose i (discreteFin j i)
        g = evaluation {L = E.coordinates} coords
        a = ST.∣ g ∣₂
        read : (t : Dec (j ≡ j)) → choose j t ≡ S.gen
        read (yes p) = cong (λ z → subst Maps z S.gen) (isSetFin j j p refl) ∙ substRefl {B = Maps} _
        read (no h) = Empty.rec (h refl)

      abstract
        nonzero : ¬ (a ≡ 1π' (suc k))
        nonzero p = S.nonzero (sym (cong ST.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM _) (cong fst (read (discreteFin j j)))))
          ∙ cong (fst (π'∘∙Hom k (E.at j))) p ∙ pres1 (snd (π'∘∙Hom k (E.at j))))

      value : Fin 2 → fst G
      value (0 , tt) = 1π' (suc k)
      value (1 , tt) = a

      abstract
        mono : (i l : Fin 2) → value i ≡ value l → i ≡ l
        mono (0 , tt) (0 , tt) _ = refl
        mono (1 , tt) (1 , tt) _ = refl
        mono (0 , tt) (1 , tt) p = Empty.rec (nonzero (sym p))
        mono (1 , tt) (0 , tt) p = Empty.rec (nonzero p)

  open import Cubical.Data.Nat using (ℕ; suc; zero) renaming (_·_ to _*_)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Properties using (isContrFin1)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import AdamsStage using (Spots; module State)
  open import ExactAccounting using (Estimate; representatives; Cosets; module Step)
  import LayerOrder

  module At (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
    private
      module A = State P b X o using (module S; module E)
      module F = π'LES A.S.q
      Y = A.S.next

    up = F.fib→A
    read = F.A→B

    module AtDegree (k : ℕ) where
      module R = LayerOrder.At P b (suc k)
      private
        module L = Step (up (suc k)) (read (suc k)) (F.B→fib k) (up k)
          (F.Ker-A→B⊂Im-fib→A (suc k))
          (λ x → F.Im-A→B⊂Ker-B→fib k _ T.∣ x , refl ∣₁)
          (F.Ker-fib→A⊂Im-B→fib k)

      size = R.size

      abstract
        cost : {G : Group₀} {d a e : ℕ} (f : GroupHom (V (suc k) X) G) →
          T.∥ Cosets (up k) d ∥₁ →
          Estimate (compGroupHom (up (suc k)) f) (V k Y) a e →
          Estimate f (V k X) (size * a) (d * e)
        cost {d = d} {a} {e} f = L.combine {c = size} {d} {a} {e} f R.bound

        free : T.∥ Cosets (up k) 1 ∥₁
        free = T.∣ (λ _ → GroupStr.1g (snd (V k X))) ,
          (λ _ _ j l _ → isContr→isProp isContrFin1 j l) ∣₁

    module AtAxis (j : A.E.Idx) where
      private
        k = A.E.m j
        module U = LayerAxis.At P b j

      abstract
        payment : isSurjective (read k) → T.∥ Cosets (up k) 2 ∥₁
        payment onto = representatives (up k) (read k)
          (λ x → F.Im-fib→A⊂Ker-A→B k _ T.∣ x , refl ∣₁) onto U.value U.mono

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; discreteℕ) renaming (_·_ to _*_)
open import Cubical.Data.Fin.Base using (any?)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import AdamsStage using (Spots; module State)
open import FreeSteenrodLayer using (module Layer)
open import BinaryTowerLES using (V; module Observation; module Op)
open import ExactAccounting using (Estimate; terminal; Cosets)
import TowerCoordinates

-- A map into an elementary or bounded 2-primary quotient satisfies
-- this condition. It is also stable under arbitrary precomposition.
Separated : {A G : Group₀} → GroupHom A G → Type₁
Separated {A} f = {W : Group₀} (g : GroupHom W A) → Op.Halves W →
  (x : fst W) → isInKer f (fst g x)

module Lower (P : Profile) (b : ℕ) where
  private module E = Layer P b using (Idx; m)

  Present : ℕ → Type
  Present k = Σ[ i ∈ E.Idx ] E.m i ≡ k

  scan : (k : ℕ) → Dec (Present k)
  scan k = any? λ i → discreteℕ (E.m i) k

  value : {k : ℕ} → Dec (Present k) → ℕ
  value (yes _) = 2
  value (no _) = 1

  module At (X : Pointed₀) (o : Spots P b X) where
    module L = BinaryLayerStep.At P b X o using (up; read; module AtDegree; module AtAxis)

    private
      one : (k : ℕ) → Present k → isSurjective (L.read k) → T.∥ Cosets (L.up k) 2 ∥₁
      one k (i , t) = subst (λ m → isSurjective (L.read m) → T.∥ Cosets (L.up m) 2 ∥₁)
        t (L.AtAxis.payment i)

    abstract
      cosets : (k : ℕ) (p : Dec (Present k)) → isSurjective (L.read k) →
        T.∥ Cosets (L.up k) (value p) ∥₁
      cosets k (yes s) = one k s
      cosets k (no _) = λ _ → L.AtDegree.free k

data Tower (X : Pointed₀) : Type₁ where
  end : Tower X
  step : (P : Profile) (b : ℕ) (o : Spots P b X) →
    Tower (State.S.next P b X o) → Tower X

last : {X : Pointed₀} → Tower X → Pointed₀
last {X} end = X
last (step P b o t) = last t

-- Remember the endpoint as a parameter. This prevents a comparison
-- of last t with a nested twelvefold fibre from unfolding every
-- previous projection and every basepoint.
EndsAt : Pointed₀ → Pointed₀ → Type₁
EndsAt X Y = Σ[ t ∈ Tower X ] last t ≡ Y

attach : {X Y : Pointed₀} (P : Profile) (b : ℕ) (o : Spots P b X) →
  EndsAt (State.S.next P b X o) Y → EndsAt X Y
attach P b o e = step P b o (fst e) , snd e

abstract
  at-end : {X Y : Pointed₀} (e : EndsAt X Y) (k : ℕ) →
    Op.Halves (V k Y) → Op.Halves (V k (last (fst e)))
  at-end e k = subst (λ Z → Op.Halves (V k Z)) (sym (snd e))

-- Silence in a degree is stronger than vanishing on the sphere.
Silent : {X : Pointed₀} → Tower X → ℕ → Type
Silent end k = Unit
Silent {X} (step P b o t) k = TowerCoordinates.At.NoAxis P b X o k × Silent t k

upper lower : {X : Pointed₀} → Tower X → ℕ → ℕ
upper end k = 1
upper {X} (step P b o t) k = BinaryLayerStep.At.AtDegree.size P b X o (suc k) * upper t k
lower end k = 1
lower (step P b o t) k = Lower.value P b (Lower.scan P b (suc k)) * lower t k

abstract
  descend : {X : Pointed₀} (t : Tower X) (k : ℕ) → Silent t k →
    Op.Halves (V k (last t)) → Op.Halves (V k X)
  descend end k s h = h
  descend {X} (step P b o t) k (s , r) h = Observation.div P b X o k
    (TowerCoordinates.At.absent P b X o k s) (descend t k r h)

  estimate : {X : Pointed₀} {G : Group₀} (t : Tower X) (k : ℕ) →
    Silent t k → Op.Halves (V k (last t)) → Op.Odd (V k X) →
    Op.Halves (V (2 + k) (last t)) →
    (f : GroupHom (V (2 + k) X) G) → Separated f →
    Estimate f (V (suc k) X) (upper t k) (lower t k)
  estimate {X} end k s h p g f d = terminal f (V (suc k) X) (d idGroupHom g)
  estimate {X} (step P b o t) k (s , r) h p g f d =
    L.AtDegree.cost (suc k) {d = Lower.value P b (Lower.scan P b (suc k))}
      {a = upper t k} {e = lower t k} f
      (Lower.At.cosets P b X o (suc k) (Lower.scan P b (suc k)) (B.realizes k odd))
      (estimate t k r h odd g (compGroupHom (B.proj (2 + k)) f)
        (λ j → d (compGroupHom j (B.proj (2 + k)))))
    where
    module L = BinaryLayerStep.At P b X o using (module AtDegree)
    module B = Observation P b X o using (Y; proj; realizes; odd)
    odd : Op.Odd (V k B.Y)
    odd = B.odd k p (descend t k r h)
