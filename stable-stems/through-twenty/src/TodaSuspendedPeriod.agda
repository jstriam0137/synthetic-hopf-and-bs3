{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaSuspendedPeriod where

-- A self-map acting trivially on the middle letter and fixing the
-- first letter forces every value of the bracket into the indeterminacy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer; isInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Susp using (suspFunConst)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import SuspendedClasses using (up∙; compose)
open import ThreeByThree using (Period)
open import StemThree.TwoPrimaryReadout using (multiply)
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as Variation
import TodaSlide
import BinaryMooreHopf
import TodaSelection
import HigherStems.TodaNaturality as Natural
open IsGroupHom

module Slide {n : ℕ} {B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B) where
  module K = Toda.Bracket f g h
  private
    module Z = Toda.Bracket f (const∙ B C) h
    p : Z.LeftNull
    p = snd (post∘∙ B f)
    q : Z.RightNull
    q = ΣPathP (refl , sym (rUnit refl))

  abstract
    zero : Z.Member (1π' (suc (suc n)))
    zero = T.∣ (p , q) , cong ∣_∣₂ (ΣPathP (funExt
      (λ { north → refl ; south → refl ; (merid _ i) j → path j i }) , refl)) ∣₁
      where
      path : sym (snd f) ∙ refl ∙ snd f ≡ refl
      path = cong (sym (snd f) ∙_) (sym (lUnit (snd f))) ∙ lCancel (snd f)

  module With {W : Group₀} (test : GroupHom (π'Gr (suc n) D) W) where
    module Read = BinaryMooreHopf.Transfer.Read f (const∙ B C) h test
    Left = (u : Read.A.Left) → isInKer test ∣ u ∘∙ suspFun∙ (fst h) ∣₂
    Right = (v : Read.A.Right) → isInKer test ∣ f ∘∙ v ∣₂

    abstract
      vanishes : Left → Right → (d : C →∙ C) →
        ∣ f ∣₂ ≡ ∣ f ∘∙ d ∣₂ → ∣ d ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
        (x : K.Classes) → K.Member x → isInKer test x
      vanishes left right d fix kill x m =
        Read.independent left right x _ (Move.middle _ kill x (Replace.member fix x m)) zero
        ∙ Cubical.Algebra.Group.Morphisms.IsGroupHom.pres1 (snd test)
        where
        module Move = TodaSlide.Left f d g h
        module Replace = Variation.SameLeftClass f (f ∘∙ d) g h

-- If uv kills the middle letter and (uv−1)k kills the first,
-- postcompose by degree k and slide uv into the middle. If
-- both variation terms vanish, the bracket has period k after one
-- suspension. Injectivity gives the same period before suspension.
module At (k u v r : ℕ) (split : u · v ≡ suc r) {n m t : ℕ} {B : Pointed₀}
  (a : S₊∙ (suc n) →∙ S₊∙ (suc t))
  (α : B →∙ S₊∙ (suc n)) (β : S₊∙ (suc m) →∙ B) where
  f = suspMap n a
  g = up∙ 1 α
  h = up∙ 1 β
  N = suc (suc m)
  Y = S₊∙ (suc (suc t))
  A = π'Gr N Y
  E = suspMapπ'Hom {A = Y} N
  left-degree = degree n v
  right-degree = degree n u
  composite = left-degree ∘∙ right-degree
  θ = degree (suc t) k
  G = π'Gr (suc n) Y
  module K = Toda.Bracket f g h
  private
    F = θ ∘∙ f
    D = up∙ 1 left-degree
    U = up∙ 1 right-degree
    d = up∙ 1 composite
    module V = GroupStr (snd G)
    module P = Natural.Post θ f g h
    module S = Slide F g h
    module W = S.With E
    module Act = TodaSelection.Degree.Action N (suc t)

    abstract
      fixed : Period (r · k) G ∣ f ∣₂ → ∣ F ∣₂ ≡ ∣ F ∘∙ d ∣₂
      fixed p = sym (cong ∣_∣₂ (cong (F ∘∙_) (compose 1 left-degree right-degree) ∙ sym (∘∙-assoc F D U))
        ∙ ordinary-source-degree n u (F ∘∙ D)
        ∙ cong (pos u ℤ[ G ]·_) (ordinary-source-degree n v F)
        ∙ sym (multiply G ∣ F ∣₂ u v)
        ∙ cong (λ j → pos j ℤ[ G ]· ∣ F ∣₂) split
        ∙ cong (∣ F ∣₂ V.·_) multiple ∙ V.·IdR _)
        where
        multiple : Period r G ∣ F ∣₂
        multiple = cong (pos r ℤ[ G ]·_) (target-degree a k) ∙ sym (multiply G ∣ f ∣₂ r k) ∙ p

      killed : ∣ composite ∘∙ α ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ d ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂
      killed p = cong ∣_∣₂ (sym (compose 1 composite α))
        ∙ cong (ST.map (up∙ 1)) p ∙ cong ∣_∣₂ (ΣPathP (suspFunConst (pt (S₊∙ (suc n))) , refl))

      action : (x : fst A) → fst E (pos k ℤ[ A ]· x) ≡ fst E (P.class-map x)
      action = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
        homPresℤ· E ∣ z ∣₂ (pos k) ∙ Act.post k z

  Left = (b : W.Read.A.Left) → ∣ b ∘∙ up∙ 2 β ∣₂ ≡ 1π' (suc N)
  Right = (c : W.Read.A.Right) → Period k A ∣ f ∘∙ c ∣₂

  -- A weaker test is enough for the period one suspension higher.
  LeftE = (b : W.Read.A.Left) → isInKer E ∣ b ∘∙ up∙ 2 β ∣₂
  RightE = (c : W.Read.A.Right) → isInKer E (pos k ℤ[ A ]· ∣ f ∘∙ c ∣₂)

  abstract
    suspends : Period (r · k) G ∣ f ∣₂ → ∣ composite ∘∙ α ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      LeftE → RightE → (x : K.Classes) → K.Member x → isInKer E (pos k ℤ[ A ]· x)
    suspends p q left right x m = action x ∙ W.vanishes left w d
      (fixed p) (killed q) (P.class-map x) (P.member x m)
      where
      w : W.Right
      w c = cong (fst E) (cong ∣_∣₂ (∘∙-assoc θ f c))
        ∙ sym (action ∣ f ∘∙ c ∣₂) ∙ right c

    order : isInjective E → Period (r · k) G ∣ f ∣₂ → ∣ composite ∘∙ α ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      Left → Right → (x : K.Classes) → K.Member x → Period k A x
    order inj p q left right x m = inj _ (suspends p q
      (λ b → cong (fst E) (left b) ∙ pres1 (snd E))
      (λ c → cong (fst E) (right c) ∙ pres1 (snd E)) x m)
