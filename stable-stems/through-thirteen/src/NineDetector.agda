{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineDetector where

-- A binary invariant detecting the distinguished bottom class suffices.
-- Its kernel contains a unique nonzero class. This eliminates the need
-- to choose pointed representatives or an entire Toda defining system.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; invGroupEquiv)
open import StableStems.Range using (module Stem)
open import NineGeometric using (A)
open import NineGeometricKernel using (b; survives)
open import MuClassification using (C₂; K; simultaneous; SplitCharts; module Charts)
open import SixClassification using (P)
import NineSplitting as N
open IsGroupHom

private
  module X = GroupStr (snd A)
  module F = GroupStr (snd C₂)
  module V = GroupStr (snd P)
  o i : fst C₂
  o = 0 , tt
  i = 1 , tt
  u v : fst K
  u = i , o
  v = o , i

Detector = Σ[ f ∈ GroupHom A C₂ ] fst f b ≡ i
Choice = Σ[ x ∈ fst A ] (¬ (x ≡ X.1g)) × (¬ (x ≡ b))

module Select (d : Detector) where
  private
    f = fst d
    Point = Σ[ a ∈ fst A ] (¬ (a ≡ X.1g)) × (fst f a ≡ o)
    other : (p : Point) → ¬ (fst p ≡ b)
    other (a , h , z) e = fzero≠fone (sym z ∙ cong (fst f) e ∙ snd d)

    module Base (t : SplitCharts) where
      e = Charts.twelve-three t
      h = GroupEquiv→GroupHom e

      abstract
        nonzero : (j : fst C₂) → ¬ (fst h (j , i) ≡ X.1g)
        nonzero j p = fzero≠fone (cong snd (sym (retEq (fst e) (o , o))
          ∙ cong (invEq (fst e)) (pres1 (snd h) ∙ sym p) ∙ retEq (fst e) (j , i)))

        point : Point
        point = fst h (j , i) , nonzero j , cong (λ l → fst f (fst h (l , i))) (sym (F.·IdR j)) ∙ pres· (snd (compGroupHom h f)) (j , o) v
          ∙ cong (F._· j) (axis j) ∙ twice j
          where
          j : fst C₂
          j = fst f (fst h v)
          axis : (k : fst C₂) → fst f (fst h (k , o)) ≡ k
          axis = ℤ/2-elim {A = λ k → fst f (fst h (k , o)) ≡ k}
            (cong (fst f) (pres1 (snd h)) ∙ pres1 (snd f))
            (cong (fst f) (Charts.mark t) ∙ snd d)
          twice : (k : fst C₂) → k F.· k ≡ o
          twice = ℤ/2-elim {A = λ k → k F.· k ≡ o} refl refl

    module Unique (p : Point) where
      module L = N.With (fst p) (fst (snd p)) (other p)
      e = L.twelve-three
      h = GroupEquiv→GroupHom e
      g = compGroupHom h f

      abstract
        first : fst g u ≡ i
        first = cong (fst f) (Charts.mark L.low) ∙ snd d

        second : fst g v ≡ o
        second = cong (fst f) L.marked ∙ snd (snd p)

        forced : (q : Point) → fst p ≡ fst q
        forced q = decide (invEq (fst e) (fst q)) (secEq (fst e) (fst q))
          where
          bad : (a : fst K) → fst g a ≡ i → fst h a ≡ fst q → fst p ≡ fst q
          bad a r s = Empty.rec (fzero≠fone (sym (snd (snd q)) ∙ cong (fst f) (sym s) ∙ r))
          B : fst K → Type₀
          B a = fst h a ≡ fst q → fst p ≡ fst q
          decide : (a : fst K) → B a
          decide (k , l) = ℤ/2-elim {A = λ j → B (j , l)}
            (ℤ/2-elim {A = λ j → B (o , j)}
              (λ s → Empty.rec (fst (snd q) (sym s ∙ pres1 (snd h))))
              (λ s → sym L.marked ∙ s) l)
            (ℤ/2-elim {A = λ j → B (i , j)} (bad u first)
              (bad (i , i) (pres· (snd g) u v ∙ cong₂ F._·_ first second)) l) k

    abstract
      unique : isProp Point
      unique p q = Σ≡Prop (λ _ → isProp× (isPropΠ λ _ → Empty.isProp⊥) (F.is-set _ _))
        (Unique.forced p q)

    chosen : Point
    chosen = T.rec unique Base.point simultaneous

  choice : Choice
  choice = fst chosen , fst (snd chosen) , other chosen

  normalized : fst f (fst choice) ≡ o
  normalized = snd (snd chosen)

private
  -- Pick a nonzero coordinate of the image of b in any supplied chart.
  Detects : fst P → Type₀
  Detects a = (¬ (a ≡ V.1g)) → Σ[ h ∈ GroupHom P C₂ ] fst h a ≡ i

  hit : (a : fst P) → Detects a
  hit (x , y , z) = ℤ/2-elim {A = λ t → Detects (t , y , z)}
    (ℤ/2-elim {A = λ t → Detects (o , t , z)}
      (ℤ/2-elim {A = λ t → Detects (o , o , t)} (λ p → Empty.rec (p refl))
        (λ _ → ((λ v → snd (snd v)) , makeIsGroupHom (λ _ _ → refl)) , refl) z)
      (λ _ → ((λ v → fst (snd v)) , makeIsGroupHom (λ _ _ → refl)) , refl) y)
    (λ _ → (fst , makeIsGroupHom (λ _ _ → refl)) , refl) x

  include : GroupHom A N.D
  fst include x = o , x
  snd include = makeIsGroupHom λ _ _ → refl

from-chart : GroupEquiv P (Stem.G 9 0) → Detector
from-chart e = compGroupHom g (fst h) , snd h
  where
  a = compGroupEquiv N.stable (invGroupEquiv e)
  g = compGroupHom include (GroupEquiv→GroupHom a)
  live : ¬ (fst g b ≡ V.1g)
  live p = survives (cong snd (sym (retEq (fst a) (o , b))
    ∙ cong (invEq (fst a)) (p ∙ sym (pres1 (snd a))) ∙ retEq (fst a) (o , X.1g)))
  h = hit (fst g b) live

to-chart : Choice → GroupEquiv P (Stem.G 9 0)
to-chart (x , nz , different) = N.With.basis x nz different

-- The two complements of the marked line are distinct. A temporary
-- chart lists them in some order, and forgetting the chart forgets
-- precisely which of them came first.
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Fin.Base using (Fin)

module Complements (t : SplitCharts) where
  private
    e = Charts.twelve-three t
    index = invEq (fst e)
    value = fst (fst e)
    abstract
      outside : (k : fst C₂) → ¬ (value (k , i) ≡ b)
      outside k p = fzero≠fone (cong snd (sym (retEq (fst e) u)
        ∙ cong index (Charts.mark t ∙ sym p) ∙ retEq (fst e) (k , i)))

      live : (k : fst C₂) → ¬ (value (k , i) ≡ X.1g)
      live k p = fzero≠fone (cong snd (sym (retEq (fst e) (o , o))
        ∙ cong index (pres1 (snd e) ∙ sym p) ∙ retEq (fst e) (k , i)))

      last : (p : Choice) → snd (index (fst p)) ≡ i
      last (x , nz , different) = test (index x) (secEq (fst e) x)
        where
        B : fst K → Type₀
        B w = value w ≡ x → snd w ≡ i
        test : (w : fst K) → B w
        test (a , b₀) = ℤ/2-elim {A = λ k → B (a , k)}
          (ℤ/2-elim {A = λ k → B (k , o)}
            (λ p → Empty.rec (nz (sym p ∙ pres1 (snd e))))
            (λ p → Empty.rec (different (sym p ∙ Charts.mark t))) a)
          (λ _ → refl) b₀

    add : Fin 2 → Choice
    add k = value (k , i) , live k , outside k
    read : Choice → Fin 2
    read p = fst (index (fst p))
    abstract
      inverse : (p : Choice) → add (read p) ≡ p
      inverse p = Σ≡Prop (λ _ → isProp× (isPropΠ λ _ → Empty.isProp⊥)
        (isPropΠ λ _ → Empty.isProp⊥))
        (cong value (≡-× refl (sym (last p))) ∙ secEq (fst e) (fst p))

  enumerate : Fin 2 ≃ Choice
  enumerate = isoToEquiv (iso add read inverse (λ k → cong fst (retEq (fst e) (k , i))))

abstract
  two : T.∥ Fin 2 ≃ Choice ∥₁
  two = T.map Complements.enumerate simultaneous

  distinct : ¬ isProp Choice
  distinct unique = T.rec Empty.isProp⊥ (λ e → fzero≠fone
    (sym (retEq e o) ∙ cong (invEq e) (unique _ _) ∙ retEq e i)) two
