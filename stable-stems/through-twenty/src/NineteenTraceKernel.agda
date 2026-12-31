{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenTraceKernel where

-- A class invisible to stabilization and to η on the octonionic
-- coordinate is σ₉η₁₆ times a class in stem eight. The composite
-- with ν₆ then vanishes, in either case for ν₆σ₉η₁₆.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import SuspensionComposition using (iterate; module Post)

private module NineteenMuKernel where
  -- The two axes in the kernel of right multiplication by η are
  -- left multiples of η. Read the third coordinate through μη².
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import StableStems.Range using (module Stem)
  open import LowProducts using (η)
  open import MuClassification using (C₂; Candidate; exists)
  import NineClassification
  open NineClassification.Basis using (stable; first; second)
  open import SixClassification using (P)
  open import SplitKernel using (a₁; a₂)
  open import MuProduct using (Nine; by-η²; module EtaSquaredPlane; right; again; module Right)
  open import NineProducts using (by-η)
  import NineSpectrumEta as Eta
  import EighthClassification as Eight
  import ElevenOrderEight
  open ST using (∣_∣₂)
  open IsGroupHom

  pre = Right.by-η (S₊∙ 15) 21
  post = π'∘∙Hom 23 (η 12)

  private
    module A = GroupStr (snd (Stem.G 8 0))
    module J (c : Candidate) where
      e = fst (fst (stable c))

      abstract
        plane : (v : fst P) → snd (snd v) ≡ (0 , tt) → isInIm by-η (e v)
        plane (x , y , z) p = subst (λ k → isInIm by-η (e (x , y , k))) (sym p)
          (ℤ/2-elim {A = λ i → (j : fst C₂) → isInIm by-η (e (i , j , (0 , tt)))}
            (ℤ/2-elim {A = λ j → isInIm by-η (e ((0 , tt) , j , (0 , tt)))}
              T.∣ A.1g , pres1 (snd by-η) ∙ sym (pres1 (snd (stable c))) ∣₁
              T.∣ Eight.ση , sym (second c) ∣₁)
            (ℤ/2-elim {A = λ j → isInIm by-η (e ((1 , tt) , j , (0 , tt)))}
              T.∣ Eight.ν̄ , sym (first c) ∣₁
              T.∣ Eight.ν̄ A.· Eight.ση , pres· (snd by-η) _ _
                ∙ cong₂ (GroupStr._·_ (snd Nine)) (sym (first c)) (sym (second c))
                ∙ sym (pres· (snd (stable c)) a₁ a₂) ∣₁) x y)

        kernel : (x : fst Nine) → isInKer by-η² x → isInIm by-η x
        kernel x t = let v = invEq (fst (stable c)) x ; p = secEq (fst (stable c)) x in
          subst (isInIm by-η) p (plane v (transport (EtaSquaredPlane.kernel c ElevenOrderEight.nonzero v)
            (cong (fst by-η²) p ∙ t)))

    e = Stem.stabilize 9 4
    b = Stem.stabilize 10 3
    abstract
      natural : (x : fst Nine) → fst (fst b) (fst right x) ≡ fst pre (fst (fst e) x)
      natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        Post.natural 21 20 11 (suspMap 19 g) 3 ∣ η 18 ∣₂

      down : (x : fst Nine) → isInKer pre (fst (fst e) x) → isInKer by-η² x
      down x p = cong (fst again)
        (sym (retEq (fst b) (fst right x)) ∙ cong (invEq (fst b))
          (natural x ∙ p ∙ sym (pres1 (snd b))) ∙ retEq (fst b) _) ∙ pres1 (snd again)

  abstract
    inner : (x : fst Nine) → isInKer by-η² x → isInIm by-η x
    inner x t = T.rec T.squash₁ (λ c → J.kernel c x t) exists

    kernel : (x : fst (Stem.G 9 4)) → isInKer pre x → isInIm post x
    kernel x p = let y = invEq (fst e) x ; s = secEq (fst e) x in
      T.map (λ { (v , t) → fst (fst (Stem.stabilize 8 6)) v ,
        sym (Post.natural 19 11 10 (η 8) 4 (fst (fst (Stem.stabilize 8 2)) v))
          ∙ cong (fst (fst e)) (Eta.commute v ∙ t) ∙ s })
        (inner y (down y (cong (fst pre) s ∙ p)))

open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (η; ν; ν·ν)
open import BS3OctonionicProjection using (projection)
open import SixteenNinthTrace using (module H; module O; up; rise; reflects; kernel-test)
open import SixteenEighthPassage using (A₉)
open import SixthTrace using (module W)
open import HopfLiftDesuspension using (suspend-composite-at)
import NineteenSquareToda as Square
module Mu = NineteenMuKernel
import SixthNuSigmaEta as Product
import EtaSigma
import StableIterate
open IsGroupHom
open ST using (∣_∣₂)

test = compGroupHom H.hom Mu.pre
action = π'∘∙Hom 24 (ν 1)
stable = iterate 24 8 12
post = π'∘∙Hom 23 (η 5)
E₈ = suspMapπ'Hom {A = S₊∙ 8} 23
Suspended = (x : π' 24 (S₊∙ 9)) → isInKer E₈ (fst post x)
private
  module A = GroupStr (snd A₉)
  module B = GroupStr (snd O.U)
  module G = GroupStr (snd (π'Gr 26 (S₊∙ 11)))
  v = (ν 1 ∘∙ σ 0) ∘∙ η 13
  f = π'∘∙Hom 24 v
  po = π'∘∙Hom 24 W.w
  p = π'∘∙Hom 23 (σ 0)
  t = compGroupHom Mu.post O.put₉
  abstract
    small : Product.Cases ∣ v ∣₂ → (x : π' 25 (S₊∙ 17)) → isInKer f x
    small (inl e) = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (ST.map (_∘∙ g)) e ∙ cong ∣_∣₂ (constantPointed≡ _ refl)
    small (inr e) = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (ST.map (_∘∙ g)) (e ∙ cong (fst (π'∘∙Hom 16 W.w)) (sym (ν·ν 3)))
        ∙ cong ∣_∣₂ (∘∙-assoc W.w Square.a g)
        ∙ cong (fst po) (Square.vanishes ∣ g ∣₂) ∙ pres1 (snd po)

    law : (x : π' 24 (S₊∙ 16)) → fst t x ≡
      fst (π'∘∙Hom 24 (σ 0 ∘∙ η 13)) (fst (iterate 23 15 1) x)
    law x = Post.natural 23 14 7 projection 1 (fst Mu.post x)
      ∙ cong (fst (π'∘∙Hom 24 (σ 0))) (Post.natural 23 15 14 (η 12) 1 x)
      ∙ assoc (fst (iterate 23 15 1) x)
      where
      assoc : (y : π' 25 (S₊∙ 17)) →
        fst (π'∘∙Hom 24 (σ 0)) (fst (π'∘∙Hom 24 (η 13)) y) ≡ fst (π'∘∙Hom 24 (σ 0 ∘∙ η 13)) y
      assoc = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (sym (∘∙-assoc (σ 0) (η 13) g))

    vanishes : (x : π' 24 (S₊∙ 16)) → isInKer action (fst t x)
    vanishes x = cong (fst action) (law x) ∙ go (fst (iterate 23 15 1) x)
      where
      go : (y : π' 25 (S₊∙ 17)) → isInKer action (fst (π'∘∙Hom 24 (σ 0 ∘∙ η 13)) y)
      go = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (sym (∘∙-assoc (ν 1) (σ 0 ∘∙ η 13) g)
          ∙ cong (_∘∙ g) (sym (∘∙-assoc (ν 1) (σ 0) (η 13))))
        ∙ small (Product.products (ν 1) (σ 0) ∣ η 13 ∣₂) ∣ g ∣₂

    low : (x : fst A₉) → isInKer stable x → isInKer up x
    low x h = reflects (fst up x) (StableIterate.At.mono 33 17 0 refl 3 (fst rise (fst up x)) h)

module Given (suspended : Suspended) where
  private
    E₉ = suspMapπ'Hom {A = S₊∙ 9} 24
    E₁₀ = suspMapπ'Hom {A = S₊∙ 10} 25
    q = π'∘∙Hom 25 (η 7)
    abstract
      dies : (x : π' 24 (S₊∙ 16)) → isInKer E₉ (fst t x)
      dies x = cong (fst E₉) (law x) ∙ Post.natural 24 16 8 (σ 0 ∘∙ η 13) 1 (fst (iterate 23 15 1) x)
        ∙ change (fst (iterate 23 15 2) x)
        ∙ cong (fst q) (sym (Post.natural 23 15 8 (σ 0) 2 x))
        ∙ sym (Post.natural 24 9 8 (η 6) 1 (fst (iterate 23 8 1) (fst p x)))
        ∙ cong (fst E₉) (sym (Post.natural 23 8 7 (η 5) 1 (fst p x)) ∙ suspended (fst p x))
        ∙ pres1 (snd E₉)
        where
        change : (u : π' 26 (S₊∙ 18)) →
          fst (π'∘∙Hom 25 (suspMap 16 (σ 0 ∘∙ η 13))) u ≡ fst q (fst (π'∘∙Hom 25 (σ 2)) u)
        change = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong (ST.map (_∘∙ g)) (cong ∣_∣₂ (suspend-composite-at 15 16 (σ 0) (η 13))
            ∙ sym EtaSigma.commute) ∙ cong ∣_∣₂ (∘∙-assoc (η 7) (σ 2) g)

      same : (x : fst A₉) → isInKer up x →
        (y : π' 24 (S₊∙ 16)) → fst Mu.post y ≡ fst H.hom x → x ≡ fst t y
      same x z y h = GroupTheory.·CancelR A₉ (A.inv (fst t y))
        (kernel-test (A._·_ x (A.inv (fst t y)))
          (pres· (snd H.hom) _ _ ∙ cong₂ B._·_ (sym h)
            (presinv (snd H.hom) _ ∙ cong B.inv (H.section (fst Mu.post y))) ∙ B.·InvR _)
          (pres· (snd up) _ _ ∙ cong₂ G._·_ z (presinv (snd up) _
            ∙ cong G.inv (cong (fst E₁₀) (dies y) ∙ pres1 (snd E₁₀))) ∙ G.·InvR _)
        ∙ sym (A.·InvR _))

  abstract
    kernel : (x : fst A₉) → isInKer stable x → isInKer test x → isInKer action x
    kernel x a b = T.rec (ST.squash₂ _ _) (λ { (v , t′) →
      cong (fst action) (same x (low x a) v t′) ∙ vanishes v }) (Mu.kernel (fst H.hom x) b)
