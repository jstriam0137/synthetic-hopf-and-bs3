{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRunCube where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)

private
  module EightRunTwo where
    -- A cyclic subgroup contains at most one nonzero involution. Here
    -- exponents supplied by the bound are below eight, so a nonzero
    -- exponent is odd times one of 1, 2 and 4.
    open import Cubical.Data.Nat using (ℕ; suc; +-comm; ·-comm)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin)
    import Cubical.Data.Empty as Empty
    open import Cubical.Relation.Nullary using (¬_)
    open import StemThree.TwoPrimaryReadout using (multiply)

    module On (G : Group₀) (a : fst G)
      (cover : (x : fst G) → T.∥ Σ[ i ∈ Fin 8 ] pos 3 ℤ[ G ]· x ≡ pos (fst i) ℤ[ G ]· a ∥₁) where
      private
        module V = GroupStr (snd G)
        pow : ℕ → fst G → fst G
        pow n = pos n ℤ[ G ]·_
        Invol : fst G → Type₀
        Invol = λ x → x V.· x ≡ V.1g
        odd : ℕ → ℕ
        odd 0 = 1
        odd (suc n) = suc (suc (odd n))
        Odd : fst G → fst G → Type₀
        Odd b x = Σ[ n ∈ ℕ ] x ≡ pow (odd n) b
        data Form (x : fst G) : Type₀ where
          zero : x ≡ V.1g → Form x
          one : Odd a x → Form x
          two : Odd (pow 2 a) x → Form x
          four : Odd (pow 4 a) x → Form x
        abstract
          same : (x : fst G) → Invol x → (n : ℕ) → pow (odd n) x ≡ x
          same x p 0 = V.·IdR x
          same x p (suc n) = V.·Assoc x x _ ∙ cong (V._· pow (odd n) x) p ∙ V.·IdL (pow (odd n) x) ∙ same x p n

          either : (x : fst G) → Invol x → (n : ℕ) → (pow n x ≡ V.1g) ⊎ (pow n x ≡ x)
          either x p 0 = inl refl
          either x p (suc n) with either x p n
          ... | inl h = inr (cong (x V.·_) h ∙ V.·IdR x)
          ... | inr h = inl (cong (x V.·_) h ∙ p)

          link : {x y : fst G} → Invol x → Invol y → (b : fst G) → Odd b x →
            (m : ℕ) → y ≡ pow m b → (y ≡ V.1g) ⊎ (y ≡ x)
          link {x} {y} p q b (n , h) m e = subst (λ z → (z ≡ V.1g) ⊎ (z ≡ x))
            (sym r) (either x p m)
            where
            r : y ≡ pow m x
            r = sym (same y q n) ∙ cong (pow (odd n)) e ∙ sym (multiply G b (odd n) m)
              ∙ cong (λ k → pow k b) (·-comm (odd n) m) ∙ multiply G b m (odd n)
              ∙ cong (pow m) (sym h)

          form : (x : fst G) → Invol x → T.∥ Form x ∥₁
          form x p = T.map (λ { (i , eq) → test i (sym (same x p 1) ∙ eq) }) (cover x)
            where
            test : (i : Fin 8) → x ≡ pow (fst i) a → Form x
            test (0 , _) e = zero e
            test (1 , _) e = one (0 , e)
            test (2 , _) e = two (0 , e ∙ multiply G a 1 2)
            test (3 , _) e = one (1 , e)
            test (4 , _) e = four (0 , e ∙ multiply G a 1 4)
            test (5 , _) e = one (2 , e)
            test (6 , _) e = two (1 , e ∙ multiply G a 3 2)
            test (suc 6 , _) e = one (3 , e)
            test (suc (suc (suc (suc (suc (suc (suc (suc n))))))) , ())
      abstract
        classify : (u : fst G) → Invol u → ¬ u ≡ V.1g →
          (x : fst G) → Invol x → T.∥ (x ≡ V.1g) ⊎ (x ≡ u) ∥₁
        classify u p nz x q = T.map2 go (form u p) (form x q)
          where
          Goal : Type₀
          Goal = (x ≡ V.1g) ⊎ (x ≡ u)
          flip : (u ≡ V.1g) ⊎ (u ≡ x) → Goal
          flip (inl e) = Empty.rec (nz e)
          flip (inr e) = inr (sym e)
          go : Form u → Form x → Goal
          go (zero h) _ = Empty.rec (nz h)
          go _ (zero h) = inl h
          go (one h) (one (n , e)) = link p q a h (odd n) e
          go (one h) (two (n , e)) = link p q a h _ (e ∙ sym (multiply G a (odd n) 2))
          go (one h) (four (n , e)) = link p q a h _ (e ∙ sym (multiply G a (odd n) 4))
          go (two (n , e)) (one h) = flip (link q p a h _ (e ∙ sym (multiply G a (odd n) 2)))
          go (four (n , e)) (one h) = flip (link q p a h _ (e ∙ sym (multiply G a (odd n) 4)))
          go (two h) (two (n , e)) = link p q (pow 2 a) h (odd n) e
          go (four h) (four (n , e)) = link p q (pow 4 a) h (odd n) e
          go (two h) (four (n , e)) = link p q (pow 2 a) h _ (e ∙ cong (pow (odd n))
            (multiply G a 2 2) ∙ sym (multiply G (pow 2 a) (odd n) 2))
          go (four (n , e)) (two h) = flip (link q p (pow 2 a) h _ (e ∙ cong (pow (odd n))
            (multiply G a 2 2) ∙ sym (multiply G (pow 2 a) (odd n) 2)))

-- Once η³ is nonzero, the third stem forces the top projection
-- to be zero or η₄η₅η₆. Both classes have preimages ending in η₆.
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (abs; pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import HopfLiftDesuspension using (suspend-composite-at)
open import FiveSphereFactor using (five-four-square)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant)
open import SuspendedEtaChain using (η₃; η₄; η₅)
open import StemSeven.JamesEta using (η₆; η₇; module W₄)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.TripleTop using (Triples)
open import StemSeven.RimRunDetect using (NonzeroCube)
open import StemSeven.JamesSuspension using (first-invariant)
open import StemSeven.JamesEtaLift using (eta-lift)
open import StemSeven.EtaPre using (module With)
open import StemSeven.EightRunProjection using (G; H; project; module On)

import StemSeven.RimRunZero as Z
import HopfInvariantSection as Split
import JamesRimPrimaryLift as J

η₄η₅η₆ = η₄ ∘∙ (η₅ ∘∙ η₆)
u : fst G
u = ST.∣ η₄η₅η₆ ∣₂
pre = With.At.by η₅ J.stage
Match = (x : π' 7 J.stage) →
  T.∥ Σ[ z ∈ π' 6 J.stage ] fst project (fst pre z) ≡ fst project x ∥₁

private
  open IsGroupHom
  module M = GroupStr (snd G)
  K = W₄.GΣ
  module N = GroupStr (snd K)
  E = W₄.E
  v = ST.∣ η₅ ∘∙ (η₆ ∘∙ η₇) ∣₂
  module D = Split.Detect H E W₄.square
    (λ p → snotz (sym whitehead-invariant ∙ cong abs p)) W₄.kernel→multiple

  module Double (A : Group₀) where
    open GroupStr (snd A)
    Two : fst A → Type₀
    Two = λ x → x · x ≡ 1g
  send : {A B : Group₀} (f : GroupHom A B) (x : fst A) →
    Double.Two A x → Double.Two B (fst f x)
  send f x p = sym (pres· (snd f) x x) ∙ cong (fst f) p ∙ pres1 (snd f)

  abstract
    raised : fst E u ≡ v
    raised = cong ST.∣_∣₂ (suspend-composite-at 4 6 η₄ (η₅ ∘∙ η₆)
      ∙ cong (η₅ ∘∙_) (suspend-composite-at 5 6 η₅ η₆))

    normalized : isInKer H u
    normalized = cong (fst H) (sym (cong ST.∣_∣₂
      (suspend-composite-at 3 5 η₃ (η₄ ∘∙ η₅)
       ∙ cong (η₄ ∘∙_) (suspend-composite-at 4 5 η₄ η₅))))
      ∙ first-invariant ST.∣ η₃ ∘∙ (η₄ ∘∙ η₅) ∣₂

    order : Double.Two K v
    order = send (π'∘∙Hom 7 η₅) ST.∣ η₆ ∘∙ η₇ ∣₂ (send (π'∘∙Hom 7 η₆) ST.∣ η₇ ∣₂
      (send (suspMapπ'Hom {A = S₊∙ 6} 6) ST.∣ η₆ ∣₂
        (send (suspMapπ'Hom {A = S₊∙ 5} 5) ST.∣ η₅ ∣₂
          (send (suspMapπ'Hom {A = S₊∙ 4} 4) ST.∣ η₄ ∣₂ (five-four-square ST.∣ η₄ ∣₂)))))

    hit : T.∥ Σ[ z ∈ π' 6 J.stage ] fst project (fst pre z) ≡ u ∥₁
    hit = T.map (λ { (w , p) → fst (With.At.by η₄ J.stage) w ,
      With.commute η₅ J.collapse _ ∙ cong (fst (With.At.by η₅ (S₊∙ 4)))
        (With.commute η₄ J.collapse w ∙ cong (fst (With.At.by η₄ (S₊∙ 4))) p)
      ∙ cong ST.∣_∣₂ (∘∙-assoc η₄ η₅ η₆) }) eta-lift

module For (q : Map) (s : Chart q) (a : π' 8 (S₊∙ 5)) (e : Triples a) (nz : NonzeroCube) where
  abstract
    dichotomy : (x : π' 7 J.stage) → T.∥ (fst project x ≡ 1π' 7) ⊎ (fst project x ≡ u) ∥₁
    dichotomy x = T.map choose (EightRunTwo.On.classify K a e v order nz _ (send E t
      (sym (cong (t M.·_) (M.·IdR t)) ∙ On.twice q s x)))
      where
      t : fst G
      t = fst project x
      choose : (fst E t ≡ N.1g) ⊎ (fst E t ≡ v) → (t ≡ M.1g) ⊎ (t ≡ u)
      choose (inl p) = inl (D.distinguishes t M.1g (Z.zero x) (pres1 (snd H)) (p ∙ sym (pres1 (snd E))))
      choose (inr p) = inr (D.distinguishes t u (Z.zero x) normalized (p ∙ sym raised))

    match : Match
    match x = T.rec T.squash₁ choose (dichotomy x)
      where
      choose : (fst project x ≡ 1π' 7) ⊎ (fst project x ≡ u) →
        T.∥ Σ[ z ∈ π' 6 J.stage ] fst project (fst pre z) ≡ fst project x ∥₁
      choose (inl p) = T.∣ 1π' 6 , cong (fst project) (pres1 (snd pre)) ∙ pres1 (snd project) ∙ sym p ∣₁
      choose (inr p) = T.map (λ { (z , r) → z , r ∙ sym p }) hit
