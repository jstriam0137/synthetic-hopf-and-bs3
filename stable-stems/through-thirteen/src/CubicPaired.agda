{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicPaired where

-- Keep the homotopy in the shuffle, together with the component
-- of the sum of the two companions. A mere shuffle would lose it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π∘∙; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HigherStems.ScalarComposition using (degree)
open import ThirdSquare using (Good)
open import ThirdStageRaise using (module M; module L)
open import CubicCompanions
open import CubicDegreeSystems using (γ; module At; module Value)
open import CubicCoefficient using (pair)
open import ThirdCyclic using (H)
open import ThreeByThree using (Period)
open import StemSeven.TorsionTransfer using (module Torsion)
import StemSeven.JamesReading as J
import CubicTerminal as T
import PointedShuffle as S
open IsGroupHom

Raw = Σ[ a ∈ (S₊∙ 11 →∙ J.stage) ] Σ[ n ∈ (S₊∙ 14 →∙ S₊∙ 7) ] Σ[ y ∈ (S₊∙ 7 →∙ J.stage) ]
  (∣ a ∣₂ ≡ pair) × (a ∘∙ α ≡ y ∘∙ n) × Period 80 D ∣ n ∣₂

private
  module Q = S.Pull c J.stage
  module X = GroupStr (snd H)
  scale = Torsion.scale D (π'-comm 12 {A = S₊∙ 7}) 80

  module AtSystem (j : Good) (s : T.For.System j) (e : T.evaluate ∣ j , s ∣₂ ≡ T.outer)
    (m : M.RightNull) (l : L.RightNull) where
    module B = At j
    module V = Value.On B.f
    module F = S.For B.y γ (degree 9 3) c
    module K = S.For B.y (degree 6 3) γ c

    p = V.P.left-null (fst (fst s))
    q = fst (snd (fst s))
    r = snd (snd (fst s))
    u = snd s
    module I = F.With u r m
    module O = K.With p q l
    a₁ = F.Outer.representative u r
    a₂ = K.Outer.representative p q
    a = ∙Π a₁ a₂
    n = ∙Π I.reverse O.reverse
    i = M.from-choices (r , m)
    o = L.from-choices (q , l)

    abstract
      represents : ∣ a ∣₂ ≡ pair
      represents = cong₂ X._·_ e (sym (V.P.value-natural (fst (fst s) , q))
        ∙ cong V.P.class-map (B.realizes (fst s)))

      shuffles : a ∘∙ α ≡ B.y ∘∙ n
      shuffles = ΣPathP (refl , sym (lUnit (snd a))) ∙ Q.pre-product a₁ a₂
        ∙ cong₂ ∙Π I.shuffle O.shuffle ∙ sym (∙Π∘∙ 13 I.reverse O.reverse B.y)

      reflects : ∣ n ∣₂ ≡ A.inv (fst i A.· fst o)
      reflects = cong₂ A._·_ (reverse I.reverse (M.representative r m) (λ _ → refl))
        (reverse O.reverse (L.representative q l) (λ _ → refl))
        ∙ π'-comm 12 {A = S₊∙ 7} (A.inv (fst i)) (A.inv (fst o))
        ∙ sym (GroupTheory.invDistr D (fst i) (fst o))

      bound : Period 80 D ∣ n ∣₂
      bound = cong (fst scale) reflects ∙ presinv (snd scale) (fst i A.· fst o)
        ∙ cong A.inv (together i o) ∙ GroupTheory.inv1g D

    data-point : Raw
    data-point = a , n , B.y , represents , shuffles , bound

abstract
  selected : ∥ Raw ∥₂
  selected = ST.elim {B = λ x → T.evaluate x ≡ T.outer → ∥ Raw ∥₂}
    (λ _ → isSetΠ λ _ → ST.squash₂)
    (λ { (j , s) e → ST.rec2 ST.squash₂ (λ m l → ∣ AtSystem.data-point j s e m l ∣₂)
      first second }) T.system refl
