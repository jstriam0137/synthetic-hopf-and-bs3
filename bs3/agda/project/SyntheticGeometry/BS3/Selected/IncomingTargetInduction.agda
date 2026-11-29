{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.ScalarPastingAssociativityData as Squares
import SyntheticGeometry.BS3.Selected.IncomingTargetDiagram as Formula

module Induction {ℓ₀ ℓ₁ ℓ₂ : Level} {X : Type ℓ₀} {Y : Type ℓ₁} {Z : Type ℓ₂}
  (f : X → Y) (g : Y → Z) (x₀ : X) where

  module Core {x₁ : X} (a : x₀ ≡ x₁) where
    module S = Squares.Step (idfun X) a
    module Chart (s : S.Data) where
      module T = Squares.Step f (S.target s)
      module Ends (t : T.Data) where
        out = cong f (S.after s) ∙ T.after t
        inc = cong f (S.before s) ∙ T.before t
        Extra : Type _
        Extra = singl a × singl (S.target s) × singl out × singl inc
          × (Σ[ e ∈ singl (g (T.finish t)) ] singl (snd e))

        contr : isContr Extra
        contr = isContrΣ (isContrSingl a) λ _ → isContrΣ (isContrSingl (S.target s)) λ _ →
          isContrΣ (isContrSingl out) λ _ → isContrΣ (isContrSingl inc) λ _ →
          isContrΣ (isContrSingl (g (T.finish t))) λ e → isContrSingl (snd e)

        Statement : Extra → Type ℓ₂
        Statement (u , v , ob , ib , e , at-end) = Formula.Diagram.Statement f g
          (fst u) a (sym (snd u)) (S.after s) (S.before s) (S.target s) (fst v) (sym (snd v))
          (S.face s) (T.after t) (T.before t) (T.target t) (T.face t)
          (fst ob) (fst ib) (sym (snd ob)) (sym (snd ib))
          (snd e) (fst at-end) (snd at-end)

      Data : Type _
      Data = Σ[ t ∈ T.Data ] Ends.Extra t
      contr : isContr Data
      contr = isContrΣ T.contractible Ends.contr

    Data : Type _
    Data = Σ[ s ∈ S.Data ] Chart.Data s
    contr : isContr Data
    contr = isContrΣ S.contractible Chart.contr

  Data : Type _
  Data = Σ[ initial ∈ singl x₀ ] Core.Data (snd initial)
  contr : isContr Data
  contr = isContrΣ (isContrSingl x₀) (λ v → Core.contr (snd v))

  Statement : Data → Type ℓ₂
  Statement (initial , s , t , extra) = Core.Chart.Ends.Statement (snd initial) s t extra

  point : Data
  point = (x₀ , refl) , Squares.point-step (idfun X) x₀ , Squares.point-step f x₀
    , (refl , refl) , (refl , refl)
    , (refl , sym (rUnit refl)) , (refl , sym (rUnit refl))
    , (g (f x₀) , refl) , (refl , refl)

  extend : Statement point → (d : Data) → Statement d
  extend base d = subst Statement (isContr→isProp contr point d) base

  all : Statement point
    → {x₁ x₂ x₃ : X} {y₀ y₁ : Y} {z : Z}
    (u a : x₀ ≡ x₁) (mark : u ≡ a)
    (b : x₁ ≡ x₂) (c : x₀ ≡ x₃) (d s : x₃ ≡ x₂) (reading : s ≡ d)
    (first-square : a ∙ b ≡ c ∙ d)
    (bg : f x₂ ≡ y₁) (cg : f x₃ ≡ y₀) (dg : y₀ ≡ y₁)
    (second-square : cong f d ∙ bg ≡ cg ∙ dg)
    (out : f x₁ ≡ y₁) (inc : f x₀ ≡ y₀)
    (out-change : out ≡ cong f b ∙ bg) (inc-change : inc ≡ cong f c ∙ cg)
    (edge at-end : g y₁ ≡ z) (change : edge ≡ at-end)
    → Formula.Diagram.Statement f g u a mark b c d s reading first-square
        bg cg dg second-square out inc out-change inc-change edge at-end change
  all base {x₁} {x₂} {x₃} {y₀} {y₁} {z}
    u a mark b c d s reading h bg cg dg hh out inc good-out good-in edge end change =
    extend base ((x₁ , a) , ((x₃ , c) , (x₂ , d) , b , h)
      , ((y₀ , cg) , (y₁ , dg) , bg , hh)
      , (u , sym mark) , (s , sym reading)
      , (out , sym good-out) , (inc , sym good-in) , (z , edge) , (end , change))
