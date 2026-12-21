{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenJamesChoice where

-- A ninth-stem choice gives an ordering of the possible James
-- readings. Choosing the least one fixes the unstable lift of 2d.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.Foundations.Equiv using (_≃_; equiv-proof; invEq; secEq; invEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (pair-label; pair-label-injective)
open import StableEtaBound using (Stable)
open import ElevenCanonicalTwo using (d)
open import ElevenJamesMap using (h; agreement)
open import ElevenJamesKernel using (H)
open import ThirdSection using (module A; f)
open import SplitKernel using (Klein)
open import SixClassification using (P)
import ThirdSection as Sec
import ThirdAxes
import PrimaryImage
import PrimaryCosets
import MuClassification as Mu
import ElevenLowChoices as L
import NineSplitting as N
import NineDetector as Nine
import JamesTest
import FiniteSelector
open IsGroupHom using (pres·; presinv)

private
  module X = GroupStr (snd A.group)
  module B = GroupStr (snd Stable)
  W = π'Gr 13 (S₊∙ 5)
  module J = GroupStr (snd W)
  t = pos 2 ℤ[ Stable ]· d
  j : GroupHom A.group W
  fst j x = fst H (fst x)
  snd j = makeIsGroupHom λ x y → pres· (snd H) (fst x) (fst y)

  -- Work with the fibre inside the eight-torsion group.
  module Over (z : fst Stable) where
    Y = Σ[ x ∈ fst A.group ] fst f x ≡ z
    is-set : isSet Y
    is-set = isSetΣSndProp X.is-set (λ _ → B.is-set _ _)

    module Base (c : Mu.Candidate) (u : fst PrimaryImage.V) (r : PrimaryCosets.Lifts u)
      (p : JamesTest.Agreement h) where
      module K = Sec.At c u r h p

      abstract
        faithful : (a b : Y) → fst j (fst a) ≡ fst j (fst b) → a ≡ b
        faithful (x , e) (y , g) w = Σ≡Prop (λ _ → B.is-set _ _)
          (GroupTheory.·CancelR A.group (X.inv y) (vanish ∙ sym (X.·InvR y)))
          where
          v : fst A.group
          v = x X.· X.inv y
          silent : isInKer j v
          silent = pres· (snd j) x (X.inv y) ∙ cong₂ J._·_ w (presinv (snd j) y) ∙ J.·InvR _
          zero : isInKer f v
          zero = pres· (snd f) x (X.inv y) ∙ cong₂ B._·_ (e ∙ sym g) (presinv (snd f) y) ∙ B.·InvR _
          vanish : v ≡ X.1g
          vanish = kerGroup≡ A.scale (ThirdAxes.At.reflect c u r h p 3 (fst v) (snd v) zero silent)

      module Shift (a : Y) where
        x = fst a
        move : fst Klein → Y
        move i = x X.· fst K.k i , pres· (snd f) x (fst K.k i)
          ∙ cong₂ B._·_ (snd a) (K.zero i) ∙ B.·IdR _

        abstract
          unique : (b : Y) → isProp (Σ[ i ∈ fst Klein ] move i ≡ b)
          unique b (i , e) (l , g) = Σ≡Prop (λ _ → is-set _ _)
            (isInjective→isMono K.k K.ki {x = i} {y = l}
              (GroupTheory.·CancelL A.group x (cong fst (e ∙ sym g))))

          hit : (b : Y) → Σ[ i ∈ fst Klein ] move i ≡ b
          hit (y , g) = T.rec (unique (y , g)) (λ { (i , e) → i , Σ≡Prop (λ _ → B.is-set _ _)
            (cong (x X.·_) e ∙ X.·Assoc x (X.inv x) y ∙ cong (X._· y) (X.·InvR x) ∙ X.·IdL y) })
            (K.covers (X.inv x X.· y) (pres· (snd f) (X.inv x) y
              ∙ cong₂ B._·_ (presinv (snd f) x) (g ∙ sym (snd a)) ∙ B.·InvL _))

        chart : fst Klein ≃ Y
        fst chart = move
        snd chart .equiv-proof b = hit b , unique b (hit b)

    abstract
      faithful : (a b : Y) → fst j (fst a) ≡ fst j (fst b) → a ≡ b
      faithful a b w = T.rec (is-set a b) (λ p → T.rec2 (is-set a b)
        (λ { c (u , r) → Base.faithful c u r p a b w }) Mu.exists PrimaryCosets.exists) agreement

      four : T.∥ Y ∥₁ → T.∥ Fin 4 ≃ Y ∥₁
      four m = T.rec T.squash₁ (λ p → T.rec T.squash₁ (λ c → T.map2
        (λ { (u , r) a → compEquiv (invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {2} {2})))
          (Base.Shift.chart c u r p a) }) PrimaryCosets.exists m) Mu.exists) agreement

    module Ordered (e : GroupEquiv P W) where
      E = fst e
      index : Y → fst P
      index a = invEq E (fst j (fst a))
      number : fst P → Fin 8
      number (i , k) = pair-label {2} {4} (i , pair-label {2} {2} k)
      key : Y → ℕ
      key a = fst (number (index a))

      abstract
        distinct : (v w : fst P) → number v ≡ number w → v ≡ w
        distinct (i , k) (l , m) p = ≡-× (cong fst q) (pair-label-injective {2} {2} {k} {m} (cong snd q))
          where
          q : Path (Fin 2 × Fin 4) (i , pair-label {2} {2} k) (l , pair-label {2} {2} m)
          q = pair-label-injective {2} {4} {i , pair-label {2} {2} k} {l , pair-label {2} {2} m} p

        separates : (a b : Y) → key a ≡ key b → a ≡ b
        separates a b p = faithful a b (sym (secEq E (fst j (fst a)))
          ∙ cong (fst E) (distinct (index a) (index b) (toℕ-injective {k = 8} p))
          ∙ secEq E (fst j (fst b)))

      choose : T.∥ Y ∥₁ → Y
      choose m = fst (FiniteSelector.Least.At.choose key separates 3 (four m))

module With (m : Nine.Choice) where
  private
    module R = N.With (fst m) (fst (snd m)) (snd (snd m))
    module LiftAt = Over t
    module Order = LiftAt.Ordered R.fourteen-five
    a : LiftAt.Y
    a = Order.choose (T.map (λ { (x , p , q) → (x , p) , q }) L.exists)

  choice : L.Choice
  choice = fst (fst a) , snd (fst a) , snd a
  open L.At choice public using (three; four)
