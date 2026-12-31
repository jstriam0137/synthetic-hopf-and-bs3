{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicColumns where

-- Modulo three all positive multipliers are units. In each
-- degree compare the unique summand with the corresponding word class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv; isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.James.LoopSuspEquiv as JL
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import StemSeven.TorsionTransfer using (inverse)
open import LoopDetection using (Killed)
open import StemSeven.WordCoordinates using (encode)
open import StemSeven.JamesPowers using (quartic; quintic)
open import JamesThreeLetterProduct using (linear; quadratic; cubic)
open import NineJamesPowers using (sextic)
open import SeventhDividedPower using (septic)
open import EighthDividedPower using (octic)
open import ThirdCubicInvariant using (Pairs; Normalized; James; Agreement; module Target; module Fourth)
open import ThirdCubicProduct using (module W; module Ninth; module Tenth)
open Ninth renaming (word to ninth)
open import CircleEleventhPower using (module Eleven)
open Tenth using () renaming (word to tenth-power)
open import ThirdCubicExtension using (U; V; Ix; X; Y)
import ThirdCubicProduct
import ThirdCubicExtension
import ThirdCubicSources
import OddJames
import LoopSphereClasses
private
  module Base = LoopSphereClasses.At 0 (isConnectedσ 1 {A = X} (sphereConnected 2))
  abstract
    bottom : (x : S₊ 2) → linear (fst encode (toSusp X x)) ≡ T.∣ x ∣ₕ
    bottom x = cong linear (cong (λ c → fst (JL.ΩΣ≃J X c) (toSusp X x))
      (isPropIsContr (isConnectedSubtr 2 1 (sphereConnected 2))
        (isConnectedSubtr' 1 2 (sphereConnected 2))) ∙ Base.one x) ∙ rUnitₖ 2 T.∣ x ∣ₕ

module On (p : Pairs) (q : Normalized p) (h : James) (a : Agreement h)
  (A : AbGroup ℓ-zero) (three : Killed 3 (AbGroup→Group A)) where
  module E = ThirdCubicExtension.On p h A
  module C = E.C
  private
    module M = ThirdCubicProduct.On h a
    module R = ThirdCubicSources.On A
    module B = R.B
    open E.At using (first; second; constant)
    open C using (column)
    open R using (source)
    K : ℕ → Type₀
    K n = coHomK-ptd n →∙ EM∙ A n

    at₂ : (f : K 2) → E.At.E.extend 2 (λ x → fst f T.∣ x ∣ₕ) ≡ fst f ∘ linear ∘ fst encode
    at₂ f = isoFunInjective (elim.isIsoPrecompose (toSusp X) 4 (λ _ → EM A 2 , hLevelEM A 2)
      (isConnectedσ 1 (sphereConnected 2))) (E.At.E.extend 2 (λ x → fst f T.∣ x ∣ₕ))
      (fst f ∘ linear ∘ fst encode) (funExt λ x → E.At.E.letter 2 (λ y → fst f T.∣ y ∣ₕ) x
        ∙ cong (fst f) (sym (bottom x)))

    at₄ : (f : K 4) → E.At.G.extend 4 (λ x → fst f T.∣ x ∣ₕ) ≡ fst f ∘ Fourth.u
    at₄ f = isoFunInjective (elim.isIsoPrecompose (toSusp Y) 6 (λ _ → EM A 4 , hLevelEM A 4)
      (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 (sphereConnected 4)))) (E.At.G.extend 4 (λ x → fst f T.∣ x ∣ₕ))
      (fst f ∘ Fourth.u) (funExt λ x → E.At.G.letter 4 (λ y → fst f T.∣ y ∣ₕ) x
        ∙ cong (fst f) (sym (Fourth.letter x)))

    abstract
      odd : (n : ℕ) → isContr (source (suc (n · 2))) → isEquiv (column (suc (n · 2)))
      odd n c = isoToIsEquiv (iso (column (suc (n · 2))) (λ _ → fst c)
        (λ _ → isContr→isProp (OddJames.On.three A n) _ _) (snd c))

      zero : isEquiv (column 0)
      zero = rCancelIsEquiv (column 0) (S.map (λ (x : EM A 0) (_ : V) (_ : Ix) → x))
        (subst isEquiv (sym (funExt (S.elim (λ _ → S.isSetPathImplicit) λ x →
          cong S.∣_∣₂ (funExt (constant 0 (λ _ → x)))))) R.final) R.initial

      two : isEquiv (column 2)
      two = rCancelIsEquiv (column 2) (fst R.input₂)
        (subst isEquiv (sym (funExt λ (f : K 2) → cong S.∣_∣₂
          (funExt (first 2 (λ _ x → fst f T.∣ x ∣ₕ)) ∙ at₂ f))) B.U₂) (snd R.input₂)

      four : isEquiv (column 4)
      four = rCancelIsEquiv (column 4) (fst R.input₄)
        (subst isEquiv (sym (funExt λ (f : K 4) → cong S.∣_∣₂
          (funExt (second 4 (λ _ x → fst f T.∣ x ∣ₕ)) ∙ cong (_∘ fst p) (at₄ f))
          ∙ cong (S.map (fst f ∘_)) q)) B.U₄) (snd R.input₄)

      six : isEquiv (column 6)
      six = rCancelIsEquiv (column 6) (fst R.input₆)
        (subst isEquiv (sym (funExt λ (f : K 6) → cong S.∣_∣₂
          (funExt (constant 6 (fst f ∘ W.linear ∘ fst Target.encode)))
          ∙ cong (S.map (fst f ∘_)) M.six)) B.U₆) (snd R.input₆)

      eight : isEquiv (column 8)
      eight = B.by-coefficient 7 3 3 (column 8) (fst R.input₈) (quartic ∘ fst encode)
        three (inverse 3 4 1 1 refl) (snd R.input₈) B.U₈ λ f →
        cong S.∣_∣₂ (funExt λ w → first 8 (λ v x → fst f (_⌣ₖ_ {n = 2} T.∣ x ∣ₕ ((W.linear ∘ fst Target.encode) v))) w
          ∙ funExt⁻ (E.J.E.Product.mixed 4 (linear ∘ fst encode) bottom
            (_⌣ₖ_ {n = 2} {m = 6}) (⌣ₖ-0ₖ 2 6) f (λ _ → (W.linear ∘ fst Target.encode) (fst h w))) w)
          ∙ cong (S.map (fst f ∘_)) M.eight

      ten : isEquiv (column 10)
      ten = B.by-coefficient 9 9 3 (column 10) (fst R.input₁₀) (quintic ∘ fst encode)
        three (inverse 3 10 1 3 refl) (snd R.input₁₀) B.U₁₀ λ f →
        cong S.∣_∣₂ (funExt λ w → second 10 (λ v x → fst f (_⌣ₖ_ {n = 4} T.∣ x ∣ₕ ((W.linear ∘ fst Target.encode) v))) w
          ∙ funExt⁻ (E.F.E.Product.mixed 4 Fourth.u Fourth.letter
            (_⌣ₖ_ {n = 4} {m = 6}) (⌣ₖ-0ₖ 4 6) f (λ _ → (W.linear ∘ fst Target.encode) (fst h w))) (fst p w))
          ∙ cong (S.map (fst f ∘_)) (cong (_⌣ M.E₁) q ∙ M.ten)

      twelve : isEquiv (column 12)
      twelve = B.by-coefficient 11 9 3 (column 12) (fst R.input₁₂) (sextic ∘ fst encode)
        three (inverse 3 10 1 3 refl) (snd R.input₁₂) B.U₁₂ λ f →
        cong S.∣_∣₂ (funExt (constant 12 (fst f ∘ W.quadratic ∘ fst Target.encode)))
          ∙ cong (S.map (fst f ∘_)) M.twelve

      fourteen : isEquiv (column 14)
      fourteen = B.by-coefficient 13 69 3 (column 14) (fst R.input₁₄) (septic ∘ fst encode)
        three (inverse 3 70 1 23 refl) (snd R.input₁₄) B.U₁₄ λ f →
        cong S.∣_∣₂ (funExt λ w → first 14 (λ v x → fst f (_⌣ₖ_ {n = 2} T.∣ x ∣ₕ ((W.quadratic ∘ fst Target.encode) v))) w
          ∙ funExt⁻ (E.J.E.Product.mixed 10 (linear ∘ fst encode) bottom
            (_⌣ₖ_ {n = 2} {m = 12}) (⌣ₖ-0ₖ 2 12) f (λ _ → (W.quadratic ∘ fst Target.encode) (fst h w))) w)
          ∙ cong (S.map (fst f ∘_)) M.fourteen

      sixteen : isEquiv (column 16)
      sixteen = B.by-coefficient 15 279 3 (column 16) (fst R.input₁₆) (octic ∘ fst encode)
        three (inverse 3 280 1 93 refl) (snd R.input₁₆) B.U₁₆ λ f →
        cong S.∣_∣₂ (funExt λ w → second 16 (λ v x → fst f (_⌣ₖ_ {n = 4} T.∣ x ∣ₕ ((W.quadratic ∘ fst Target.encode) v))) w
          ∙ funExt⁻ (E.F.E.Product.mixed 10 Fourth.u Fourth.letter
            (_⌣ₖ_ {n = 4} {m = 12}) (⌣ₖ-0ₖ 4 12) f (λ _ → (W.quadratic ∘ fst Target.encode) (fst h w))) (fst p w))
          ∙ cong (S.map (fst f ∘_)) (cong (_⌣ M.E₂) q ∙ M.sixteen)

      eighteen : isEquiv (column 18)
      eighteen = B.by-coefficient 17 279 3 (column 18) (fst R.input₁₈) (ninth ∘ fst encode)
        three (inverse 3 280 1 93 refl) (snd R.input₁₈) B.U₁₈ λ f →
        cong S.∣_∣₂ (funExt (constant 18 (fst f ∘ W.cubic ∘ fst Target.encode)))
          ∙ cong (S.map (fst f ∘_)) M.eighteen

      twenty : isEquiv (column 20)
      twenty = B.by-coefficient 19 2799 3 (column 20) (fst R.input₂₀) (tenth-power ∘ fst encode)
        three (inverse 3 2800 1 933 refl) (snd R.input₂₀) B.U₂₀ λ f →
        cong S.∣_∣₂ (funExt λ w → first 20 (λ v x → fst f (_⌣ₖ_ {n = 2} T.∣ x ∣ₕ ((W.cubic ∘ fst Target.encode) v))) w
          ∙ funExt⁻ (E.J.E.Product.mixed 16 (linear ∘ fst encode) bottom
            (_⌣ₖ_ {n = 2} {m = 18}) (⌣ₖ-0ₖ 2 18) f (λ _ → (W.cubic ∘ fst Target.encode) (fst h w))) w)
          ∙ cong (S.map (fst f ∘_)) M.twenty

      twenty-two : isEquiv (column 22)
      twenty-two = B.by-coefficient 21 15399 3 (column 22) (fst R.input₂₂) (Eleven.word ∘ fst encode)
        three (inverse 3 15400 1 5133 refl) (snd R.input₂₂) B.U₂₂ λ f →
        cong S.∣_∣₂ (funExt λ w → second 22 (λ v x → fst f (_⌣ₖ_ {n = 4} T.∣ x ∣ₕ ((W.cubic ∘ fst Target.encode) v))) w
          ∙ funExt⁻ (E.F.E.Product.mixed 16 Fourth.u Fourth.letter
            (_⌣ₖ_ {n = 4} {m = 18}) (⌣ₖ-0ₖ 4 18) f (λ _ → (W.cubic ∘ fst Target.encode) (fst h w))) (fst p w))
          ∙ cong (S.map (fst f ∘_)) (cong (_⌣ M.E₃) q ∙ M.last)

  abstract
    below : C.Below 18
    below = ((((((((((((((((((zero , odd 0 R.odd₁) , two) , odd 1 R.odd₃) , four) , odd 2 R.odd₅) , six) ,
      odd 3 R.odd₇) , eight) , odd 4 R.odd₉) , ten) , odd 5 R.odd₁₁) , twelve) ,
      odd 6 R.odd₁₃) , fourteen) , odd 7 R.odd₁₅) , sixteen) , odd 8 R.odd₁₇) , eighteen)

    through-nineteen : C.Below 19
    through-nineteen = below , odd 9 R.odd₁₉

    through-twenty-one : C.Below 21
    through-twenty-one = (through-nineteen , twenty) , odd 10 R.odd₂₁

    through-twenty-two : C.Below 22
    through-twenty-two = through-twenty-one , twenty-two
