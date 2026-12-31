{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenBinaryChart where

-- The two middle groups are the same marked quotient. The
-- Whitehead kernel has nonzero second coordinate independently
-- of the choice of the S⁹ chart.

open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T

private module DyadicSkewQuotient where
  -- Quotient C₂ʳ × C₄ by an involution outside the first axis,
  -- for r ≥ 2. Adjust the second generator by a quarter turn on
  -- the first axis if needed. The first marking is unchanged.
  open import Cubical.Foundations.Equiv using (secEq; retEq)
  open import Cubical.Foundations.Isomorphism using (Iso; invIso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; snotz)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
  open import Cubical.Data.Sigma using (≡-×; _×_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import StemSeven.TorsionTransfer using (Comm)
  open import StemThree.FiniteFamilyBound
  open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
  open import DyadicPowers using (dyadic; natural; size)
  open import CyclicDyadicPair using (Independent; module Pair)
  open IsGroupHom

  module At (r m : ℕ) (e : size (suc (suc r)) ≡ 2 + m) where
    module X = Pair (suc r) 1 m 2 e refl using (module A; module B; C)
    module Y = Pair (suc r) 0 m 0 e refl using (module With; C)
    module U = GroupStr (snd X.A.C)
    module V = GroupStr (snd X.B.C)
    module B = GroupStr (snd X.C)
    include : GroupHom X.A.C X.C
    include = (λ x → x , V.1g) , makeIsGroupHom λ _ _ → refl
    one : fst X.C
    one = fst include X.A.one
    l : fst X.C
    l = fst include X.A.middle

    Mark : (G : Group₀) (x : fst G) → Type₀
    Mark G x = Σ[ a ∈ GroupEquiv Y.C G ] fst (fst a) (X.A.one , (0 , tt)) ≡ x

    module Given {G : Group₀} (comm : Comm G) (f : GroupHom X.C G) (onto : isSurjective f)
      (z : fst X.C) (d : dyadic X.C 1 z ≡ B.1g) (nz : ¬ (z ≡ B.1g))
      (kill : isInKer f z) (kernel : (v : fst X.C) → isInKer f v → (v ≡ B.1g) ⊎ (v ≡ z))
      (live : ¬ isInKer f l) where
      private
        module A = GroupStr (snd G)
        abstract
          second : snd z ≡ X.B.middle
          second = Sum.rec no (λ p → p) (X.B.classify (snd z) (cong snd d))
            where
            no : snd z ≡ V.1g → snd z ≡ X.B.middle
            no q = Sum.rec (λ p → Empty.rec (nz (≡-× p q)))
              (λ p → Empty.rec (live (cong (fst f) (sym (≡-× p q)) ∙ kill)))
              (X.A.classify (fst z) (cong fst d))

          half : Σ[ t ∈ fst X.A.C ] t U.· t ≡ fst z
          half = Sum.rec (λ p → U.1g , U.·IdR _ ∙ sym p)
            (λ p → dyadic X.A.C r X.A.one , sym p)
            (X.A.classify (fst z) (cong fst d))

        insert : Fin 2 → Fin 4
        insert (0 , _) = (0 , tt)
        insert (1 , _) = (1 , tt)
        insert (2 , ())
        read : fst Y.C → fst G
        read (i , j) = fst f (i , insert j)

        abstract
          cover : (j : Fin 4) → (Σ[ u ∈ Fin 2 ] insert u ≡ j)
            ⊎ (Σ[ u ∈ Fin 2 ] insert u ≡ j V.· X.B.middle)
          cover (0 , _) = inl ((0 , tt) , refl)
          cover (1 , _) = inl ((1 , tt) , refl)
          cover (2 , _) = inr ((0 , tt) , refl)
          cover (3 , _) = inr ((1 , tt) , refl)
          cover (4 , ())

          smaller : (v : fst X.C) → Σ[ y ∈ fst Y.C ] read y ≡ fst f v
          smaller (i , j) = Sum.rec
            (λ { (u , t) → (i , u) , cong (λ k → fst f (i , k)) t })
            (λ { (u , t) → (i U.· fst z , u) ,
              cong (λ k → fst f (i U.· fst z , k)) (t ∙ cong (j V.·_) (sym second))
              ∙ pres· (snd f) (i , j) z ∙ cong (fst f (i , j) A.·_) kill ∙ A.·IdR _ })
            (cover j)

          small : Bound ((2 + m) · 2) (fst G)
          small = surjection-bound read (λ y → T.map
            (λ { (v , t) → fst (smaller v) , snd (smaller v) ∙ t }) (onto y))
            (isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2 + m} {2})) (fin-bound _))

        t : fst X.C
        t = fst half , X.B.one
        g = compGroupHom include f

        abstract
          even : (v : fst X.C) → isInKer f v → (fst (snd v) ≡ 0) ⊎ (fst (snd v) ≡ 2)
          even v p = Sum.rec (λ q → inl (cong (λ w → fst (snd w)) q))
            (λ q → inr (cong fst (cong snd q ∙ second))) (kernel v p)

          odd : (v : fst X.C) → fst (snd v) ≡ 1 → ¬ isInKer f v
          odd v p k = Sum.rec (λ e → snotz (sym p ∙ e))
            (λ e → snotz (sym (Cubical.Data.Nat.injSuc (sym p ∙ e)))) (even v k)

          same : ¬ (dyadic G (suc r) (fst f one) ≡ fst f t)
          same q = odd (l B.· t) refl
            (pres· (snd f) l t ∙ cong (A._· fst f t) (natural g (suc r) X.A.one ∙ q)
              ∙ sym (pres· (snd f) t t) ∙ cong (fst f) (≡-× (snd half) (sym second)) ∙ kill)

          axes : Independent G (suc r) 0 (fst f one) (fst f t)
          axes = (sym (natural g (suc (suc r)) X.A.one) ∙ cong (fst g) (X.A.period X.A.one) ∙ pres1 (snd g)) ,
            (sym (pres· (snd f) t t) ∙ cong (fst f) (≡-× (snd half) (sym second)) ∙ kill) ,
            (λ p → live (natural g (suc r) X.A.one ∙ p)) , odd t refl , same

        module W = Y.With G comm (fst f one) (fst f t) axes using (chart; first)
      result : Mark G (fst f one)
      result = W.chart small , W.first

    module Over {R G : Group₀} (comm : Comm G) (E : GroupHom R G) (onto : isSurjective E)
      (w : fst R) (order : dyadic R 1 w ≡ GroupStr.1g (snd R))
      (nz : ¬ (w ≡ GroupStr.1g (snd R))) (kill : isInKer E w)
      (kernel : (v : fst R) → isInKer E v → (v ≡ GroupStr.1g (snd R)) ⊎ (v ≡ w))
      (x : fst R) (independent : ¬ (dyadic R (suc r) x ≡ w)) (marked : GroupEquiv X.C R)
      (value : fst (fst marked) one ≡ x)
      (middle : ¬ (l ≡ B.1g)) where
      private
        module A = GroupStr (snd R)
        u = GroupEquiv→GroupHom marked
        g = GroupEquiv→GroupHom (invGroupEquiv marked)
        f = compGroupHom u E
        z = fst g w
        abstract
          inv : (a b : fst X.C) → fst u a ≡ fst u b → a ≡ b
          inv a b p = sym (retEq (fst marked) a) ∙ cong (fst g) p ∙ retEq (fst marked) b

          twice : dyadic X.C 1 z ≡ B.1g
          twice = sym (natural g 1 w) ∙ cong (fst g) order ∙ pres1 (snd g)
          nonzero : ¬ (z ≡ B.1g)
          nonzero p = nz (sym (secEq (fst marked) w) ∙ cong (fst u) p ∙ pres1 (snd u))
          killed : isInKer f z
          killed = cong (fst E) (secEq (fst marked) w) ∙ kill
          size-two : (a : fst X.C) → isInKer f a → (a ≡ B.1g) ⊎ (a ≡ z)
          size-two a h = Sum.map (λ p → inv a _ (p ∙ sym (pres1 (snd u))))
            (λ p → sym (retEq (fst marked) a) ∙ cong (fst g) p) (kernel (fst u a) h)
          live : ¬ isInKer f l
          live h = Sum.rec middle (λ p → independent
            (cong (dyadic R (suc r)) (sym value)
              ∙ sym (natural (compGroupHom include u) (suc r) X.A.one)
              ∙ cong (fst u) p ∙ secEq (fst marked) w)) (size-two l h)
          hit : isSurjective f
          hit y = T.map (λ { (v , t) → fst g v , cong (fst E) (secEq (fst marked) v) ∙ t }) (onto y)

        module W = Given comm f hit z twice nonzero killed size-two live using (result)

      result : Mark G (fst E x)
      result = fst W.result , snd W.result ∙ cong (fst E) value

open import Cubical.Data.Nat using (snotz)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import MarkedSixth using (sixth-stem)
open import FourteenthDescent using (A₉; module Nine; nine)
open import FourteenTwelfthSplit using (A₁₀; A₁₁; E₁₀; ten-equiv)
open import SevenBinaryChart using (Live)
open import FourteenOctonionKernel using (σ²₉)
open import NineWhiteheadCube using (wν²; module D; killed)
open import CyclicDyadic using (module Powers)
open import DyadicPowers using (dyadic)
import NineSeparation as S
import NineBinaryChart as N
import BinaryWhiteheadColumn

import SixteenFourChart

module Q = DyadicSkewQuotient.At 2 14 refl
module K = BinaryWhiteheadColumn.Column (sixth-stem 9) D.attaching Nine.E D.killed
  (D.preimage (2 , refl) (1 , refl))
σ²₁₀ = fst Nine.E σ²₉
σ²₁₁ = fst E₁₀ σ²₁₀

private
  abstract
    order : dyadic A₉ 1 wν² ≡ 1π' 23
    order = sym (Powers.read A₉ 1 wν²) ∙ K.period
    separate : ¬ (dyadic A₉ 3 σ²₉ ≡ wν²)
    separate p = S.separate (Powers.read A₉ 3 σ²₉ ∙ p)

  module At (m : SixteenFourChart.Mark A₉ σ²₉) where
    module U = Q.Over (π'-comm 22 {A = S₊∙ 10}) Nine.E nine wν² order S.live killed
      (K.kernel S.live) σ²₉ separate (fst m) (snd m)
      (λ p → snotz (cong (λ v → fst (fst v)) p))

abstract
  marked : Live → T.∥ Q.Mark A₁₀ σ²₁₀ ∥₁
  marked l = T.map (λ m → At.U.result m) (N.nine l)

  next : Live → T.∥ Q.Mark A₁₁ σ²₁₁ ∥₁
  next l = T.map (λ { (e , p) → compGroupEquiv e ten-equiv , cong (fst E₁₀) p }) (marked l)

  twenty-four-ten : Live → T.∥ GroupEquiv Q.Y.C A₁₀ ∥₁
  twenty-four-ten l = T.map fst (marked l)

  twenty-five-eleven : Live → T.∥ GroupEquiv Q.Y.C A₁₁ ∥₁
  twenty-five-eleven l = T.map fst (next l)
