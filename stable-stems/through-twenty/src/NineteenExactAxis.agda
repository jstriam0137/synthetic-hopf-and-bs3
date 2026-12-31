{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenExactAxis where

-- Bar-sigma has order two, so the coset representative in the
-- earlier chart may be used directly as the short generator.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import DyadicPowers using (module Op)
open import StableTower
open import HigherBinary using (module Stem19)
open import StemSeven.TorsionTransfer using (Comm)
open import DyadicPowers using (dyadic; natural)
open import NineteenExponent using (A; module P; exponent)
import NineteenTail
import BarSigmaLive

private module NineteenCriterion where
  -- A single degree-twenty realization of g suffices for the
  -- long class to retain its full order eight. The additional
  -- binary axis is a translate of the bar-sigma bracket.
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective; isPropIsInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import DivisibleKernel using (Divides; module Along)
  open import BarSigmaOrder using (X; InBracket; four)
  import StableTimeline
  import CyclicCosetComplement
  import AdamsDoubleReadout as Read
  open ST using (∣_∣₂)
  open IsGroupHom

  module Model = CyclicCosetComplement.Along 1 6 refl using (module Given; Mark)
  Chart = Σ[ x ∈ fst A ] Σ[ b ∈ fst X ] InBracket b × Model.Mark A x (fst P.binary b)
  private
    abstract
      comm : Comm A
      comm x y = Σ≡Prop (isPropIsInKer (Stem19.A.Test.mul 4))
        (π'-comm 38 {A = S₊∙ 21} (fst x) (fst y))

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (X₄; o₄; module B₄; module D₄; o₅; module B₅; o₆; module B₆; module D₇; module D₈; h₁)
    Target = Read.At.Hit 64 X₄ ∣ o₄ (8 , tt) ∣₂
    module With (mono₅ : isInjective (B₅.proj 64)) (mono₆ : isInjective (B₆.proj 64)) (hit : Target) where
      open NineteenTail.For {G = A} P.binary BarSigmaLive.divides t mono₅ mono₆
        using (f₉; p₉; f₄; d₄; onto; early; module H)
      private
        abstract
          mono₄ : isInjective (B₄.proj 64)
          mono₄ = T.rec (isPropIsInjective _) (λ { (v , nz) →
            D₄.injects 64 (D₄.Single.onto (8 , tt) tt ∣ v ∣₂ nz) }) hit

          mono : isInjective p₉
          mono x e = D₈.vacant 64 tt _ (D₇.vacant 64 tt _ (mono₆ _ (mono₅ _ (mono₄ _ e))))

          div : Divides f₉
          div = Along.ascend p₉ f₄ d₄ (λ y → onto _) mono

      abstract
        survives : (x : fst H.X) → H.Mark x → ¬ (dyadic A 2 (fst f₉ x) ≡ Op.1g A)
        survives x nz e = T.rec Empty.isProp⊥ (λ { (v , a , d) →
          T.rec Empty.isProp⊥ (λ { (w , c , g) →
            T.rec Empty.isProp⊥ (λ { (u , _ , h) →
              H.detects x nz u (sym d ∙ cong (Op.twice H.X) (sym g)
                ∙ cong (dyadic H.X 2) (sym h)) }) (div w c) }) (div v a) })
          (div (dyadic H.X 2 x) (natural f₉ 2 x ∙ e))

        obtain : (x : fst H.X) → H.Mark x → (b : fst X) → InBracket b →
          ((y : fst H.X) → ¬ (fst P.binary b ≡ fst f₉ y)) → T.∥ Chart ∥₁
        obtain x nz b m off = T.map (λ v → fst f₉ x , b , m , v)
          (Model.Given.result comm Stem19.bound (fst f₉ x) (fst P.binary b)
            (exponent (fst f₉ x)) (survives x nz)
            (sym (natural P.binary 2 b) ∙ cong (fst P.binary) (four b m) ∙ pres1 (snd P.binary))
            (λ j q → off (pos (fst j) ℤ[ H.X ]· x) (q ∙ sym (homPresℤ· f₉ x (pos (fst j))))))

        classified : T.∥ Chart ∥₁
        classified = T.rec2 T.squash₁ (λ { (x , nz) (b , m , off) → obtain x nz b m off }) H.source early

open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer)
open import CyclicDyadicPair using (Independent; module Pair)
open import BarSigmaChoice using (σ̄; binary; member; unique; survives; period)

import KappaEtaToda
import KappaNuSquare
import TwentyFourfold
open IsGroupHom

module M = Pair 2 0 6 0 refl refl
i : fst M.C
i = (1 , tt) , (0 , tt)
j : fst M.C
j = (0 , tt) , (1 , tt)

Long = Σ[ x ∈ fst A ] Independent A 2 0 x binary
Marked = Σ[ e ∈ GroupEquiv M.C A ] fst (fst e) j ≡ binary
private
  abstract
    comm : Comm A
    comm x y = Σ≡Prop (isPropIsInKer (Stem19.A.Test.mul 4))
      (π'-comm 38 {A = S₊∙ 21} (fst x) (fst y))

    short : Op.twice A binary ≡ Op.1g A
    short = sym (pres· (snd P.binary) σ̄ σ̄) ∙ cong (fst P.binary) period ∙ pres1 (snd P.binary)

  module Over (t : T₁₂) where
    open NineteenTail.For {G = A} P.binary BarSigmaLive.divides t
      (KappaEtaToda.Over.mono t) (KappaNuSquare.Over.mono t) using (f₉; early; module H)
    module V = NineteenCriterion.Over.With t (KappaEtaToda.Over.mono t)
      (KappaNuSquare.Over.mono t) (TwentyFourfold.Over.hit t)
    abstract
      obtain : T.∥ Long ∥₁
      obtain = T.map2 (λ { (x , nz) (b , m , off) → fst f₉ x ,
        exponent (fst f₉ x) , short , V.survives x nz , survives ,
        λ e → off (dyadic H.X 2 x) (cong (fst P.binary) (unique b m)
          ∙ sym e ∙ sym (natural f₉ 2 x)) }) H.source early

abstract
  exists : T.∥ Long ∥₁
  exists = T.rec T.squash₁ Over.obtain exists₁₂

module Given (l : Long) where
  module U = M.With A comm (fst l) binary (snd l)
  chart : GroupEquiv M.C A
  chart = U.chart Stem19.bound
  abstract
    first : fst (fst chart) i ≡ fst l
    first = U.first

    second : fst (fst chart) j ≡ binary
    second = U.second

abstract
  marked : T.∥ Marked ∥₁
  marked = T.map (λ l → Given.chart l , Given.second l) exists
