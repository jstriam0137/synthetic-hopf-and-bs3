{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenZetaLift where

-- With w of Hopf invariant two, the bracket ⟨w, η, η²σ⟩
-- lifts a primitive binary generator of π₂₂(S¹¹).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HigherStems.Toda as Toda

private module LoopTodaNaturality where
  -- A map of loop spaces need not preserve all Toda brackets.
  -- With suspended second and third entries the adjunction provides
  -- compatible representatives in the two brackets.
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Sigma using (ΣPathP; _×_)
  open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ⁻; botᵣ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import SuspensionComposition using (S)
  open import SuspendedClasses using (normalize)
  import LoopHopf
  import TodaAdjunction
  import HigherStems.TodaNaturality as Natural
  open IsGroupHom
  open ST using (∣_∣₂)

  module At {a b c : ℕ} (X Y : Pointed₀)
    (h : Ω (Susp∙ (typ X)) →∙ Ω (Susp∙ (typ Y)))
    (w : S (suc c) →∙ Susp∙ (typ X)) (v : S (suc c) →∙ Susp∙ (typ Y))
    (g : S b →∙ S c) (t : S a →∙ S b) where
    module L = LoopHopf.Between X Y using (module Source; module Target; H)
    private
      module A = L.Source

      f = botᵣ⁻ {A = X} (suc c) w
      G = suspMap b g
      U = suspMap a t
      module K = Toda.Bracket f g t using (from-null-classes)
      module P = Natural.Post h f g t using (member)
      module D = TodaAdjunction.On X f g t w G U using (send)
      module E = TodaAdjunction.On Y (h ∘∙ f) g t v G U using (send)
      e = fst (A.adj b)
      up = A.up (suc a)
      module V = GroupStr (snd (π'Gr (suc (suc a)) (Susp∙ (typ X))))
      module W = GroupStr (snd (π'Gr (suc (suc a)) (Susp∙ (typ Y))))
      j = π'∘∙Hom (suc a) h
      H = L.H h (suc a)
      abstract
        left : ∣ w ∘∙ G ∣₂ ≡ 1π' (suc (suc b)) → ∣ f ∘∙ g ∣₂ ≡ 1π' (suc b)
        left q = isoFunInjective e ∣ f ∘∙ g ∣₂ (1π' (suc b))
          (cong ∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
            , rUnit refl) ∙ cong (botᵣ {A = X} (suc c) f ∘∙_) (normalize b g)) ∙ cong (ST.map (_∘∙ G)) (Iso.sec (fst (A.adj c)) ∣ w ∣₂)
            ∙ q ∙ sym (pres1 (snd (A.up b))))

        compare : (x : fst (π'Gr (suc a) (Ω (Susp∙ (typ X))))) →
          fst H (V.inv (fst up x)) ≡ W.inv (fst (L.Target.up (suc a)) (fst j x))
        compare x = presinv (snd H) (fst up x)
          ∙ cong W.inv (cong (λ u → fst (L.Target.up (suc a)) (fst j u)) (Iso.ret (fst (A.adj (suc a))) x))

    Source = Toda.Bracket.Member w G U
    Target = Toda.Bracket.Member v G U
    abstract
      lift-both : fst (L.H h c) ∣ w ∣₂ ≡ ∣ v ∣₂ →
        ∣ w ∘∙ G ∣₂ ≡ 1π' (suc (suc b)) → ∣ g ∘∙ t ∣₂ ≡ 1π' (suc a) →
        T.∥ Σ[ x ∈ fst (π'Gr (suc (suc a)) (Susp∙ (typ X))) ] Source x × Target (fst H x) ∥₁
      lift-both mark q r = T.map (λ { (z , m) → V.inv (fst up z) ,
        D.send (Iso.sec (fst (A.adj c)) ∣ w ∣₂)
          (cong ∣_∣₂ (normalize b g)) (cong ∣_∣₂ (normalize a t)) z m ,
        subst Target (sym (compare z)) (E.send mark (cong ∣_∣₂ (normalize b g))
          (cong ∣_∣₂ (normalize a t)) (fst j z) (P.member z m)) }) (K.from-null-classes (left q) r)

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import LowProducts using (η)
open import HopfLiftDesuspension using (suspend-composite-at)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import ThreeByThree using (Period)
open import SixHopfParity using (I₁₁; id₁₁; module L)
open import SixteenSixExact using (A₆; Y; H)
open import ZetaBracketParity using (a; b; c; odd)
open import FourteenSixComplete using (primitive-value)
import SixteenSixDouble as D

import SixJames
open IsGroupHom
open S using (∣_∣₂)

private
  E = suspMapπ'Hom {A = S₊∙ 9} 18
  abstract
    right : ∣ η 7 ∘∙ b ∣₂ ≡ 1π' 20
    right = T.rec (S.squash₂ _ _) (λ { (z , m , _) →
      T.rec (S.squash₂ _ _) (λ { ((p , q) , _) →
        cong ∣_∣₂ (sym (suspend-composite-at 9 18 (η 6) a))
          ∙ cong (fst E) (cong ∣_∣₂ q) ∙ pres1 (snd E) }) m }) primitive-value

module With (h : SixJames.James) (w : S₊∙ 11 →∙ S₊∙ 6) where
  module K = Toda.Bracket w (η 8) c using (Member)
  private module V = LoopTodaNaturality.At (S₊∙ 5) (S₊∙ 10) h w (degree 10 2) (η 7) b using (lift-both)
  abstract
    lift-odd : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁ →
      T.∥ Σ[ x ∈ fst A₆ ] K.Member x × (¬ Period 252 Y (fst (H h) x)) ∥₁
    lift-odd q = T.map (λ { (x , m , n) → x , m , odd (fst (H h) x) n })
      (V.lift-both (q ∙ pinchMultiple-class 10 2 (idfun∙ _)) (D.Section.kill-η w) right)
