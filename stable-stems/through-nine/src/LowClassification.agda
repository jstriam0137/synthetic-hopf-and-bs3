{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowClassification where

-- The remaining unstable groups in stem eight, together with the
-- neighbouring value at S² obtained by the complex Hopf fibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; isEquiv; rCancelIsEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import UnstableClient using (eleven-five; hopf)
import StemSeven.RimRunJames as Pairs
import EighthClassification as Eight
import JamesTest as J
import SourceExponent
import SourceHalves
import LowDescent
import StemEightBound as B
open B public using (A₃; A₄; A₅; A₆; C₂; E₃)

abstract
  bound : B.SourceTwo
  bound = SourceHalves.reduce SourceExponent.exponent
    (T.map (λ { (h , p) → h , p , Eight.James.halves h p }) Pairs.extension)

private module Low = B.Low bound

eleven-three : GroupEquiv C₂ A₃
eleven-three = Low.eleven-three

twelve-four : GroupEquiv C₂ A₄
twelve-four = Low.twelve-four

thirteen-five : GroupEquiv C₂ A₅
thirteen-five = Low.thirteen-five

fourteen-six : GroupEquiv (DirProd (ℤGroup/ 24) C₂) A₆
fourteen-six = Low.fourteen-six

eleven-two : GroupEquiv C₂ (π'Gr 10 (S₊∙ 2))
eleven-two = Low.eleven-two

-- The two successive suspensions preserve the generator. Every
-- compatible James–Hopf map sends it to the unique nonzero element.
generator : fst A₃
generator = fst (fst eleven-three) (1 , tt)

suspend-three : fst E₃ generator ≡ fst (fst twelve-four) (1 , tt)
suspend-three = refl

suspend-four : fst LowDescent.Five.E₄ (fst (fst twelve-four) (1 , tt))
  ≡ fst (fst thirteen-five) (1 , tt)
suspend-four = refl

hopf-lift : fst (fst (hopf 8)) generator ≡ fst (fst eleven-two) (1 , tt)
hopf-lift = refl

module James (h : J.James) (p : J.Agreement h) where
  open J.On h p using (H)
  private
    c = fst eleven-five
    E = fst eleven-three
    open IsGroupHom
    mono = isInjective→isMono H (SourceHalves.On.injective h p SourceExponent.exponent (Eight.James.halves h p))

    at-one : (b : fst C₂) → fst c b ≡ fst H generator → b ≡ (1 , tt)
    at-one = ℤ/2-elim {A = λ b → fst c b ≡ fst H generator → b ≡ (1 , tt)}
      (λ eq → Empty.rec (fzero≠fone {k = 0}
        (sym (retEq E (0 , tt)) ∙ cong (invEq E) (mono
          (cong (fst H) (pres1 (snd eleven-three)) ∙ pres1 (snd H)
            ∙ sym (pres1 (snd eleven-five)) ∙ eq)) ∙ retEq E (1 , tt)))) (λ _ → refl)

  abstract
    detects : fst H generator ≡ fst c (1 , tt)
    detects = sym (secEq c (fst H generator)) ∙ cong (fst c)
      (at-one (invEq c (fst H generator)) (secEq c (fst H generator)))

    equivalence : isEquiv (fst H)
    equivalence = rCancelIsEquiv (fst H) (fst E)
      (subst isEquiv (funExt (ℤ/2-elim {A = λ b → fst c b ≡ fst H (fst E b)}
        (pres1 (snd eleven-five) ∙ sym (pres1 (snd H)) ∙ sym (cong (fst H) (pres1 (snd eleven-three))))
        (sym detects))) (snd c)) (snd E)
