{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuProduct where

-- Precomposition by the suspended complex Hopf map. Compute it on
-- the three marked coordinates of the ninth stable stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.SeventhRange using (projection)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (η; ν; module StableRight; η³≡12ν)
open import SuspensionComposition using (S; raise)
open import StableStems.Vanishing using (fourth-stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MuClassification using (Candidate; exists)
open import NineClassification using (stable; μ; cube; sigma; third)
open import SplitKernel using (C₂; a₁; a₂; a₃)
open import SixClassification using (P)
open import SpectrumCharts using (from-base)
open import NinthStemCandidate using (module Bracket)
import MooreToda

open IsGroupHom

-- Works for arbitrary targets and also in the unstable range.
-- At k the source of the action is π_{k+3}(A).
module Right (A : Pointed₀) (k : ℕ) where
  private
    m = suc (k + 1)
    n = suc (k + 2)
    H = π'Gr n A

  by-η : GroupHom (π'Gr m A) H
  by-η = StableRight.precompose 1 k (η k) A

  abstract
    twice : (x : π' (suc m) A) →
      pos 2 ℤ[ H ]· fst by-η x ≡ 1π' (suc n)
    twice = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      let h = π'∘∙Hom n f in
      sym (homPresℤ· h ∣ η k ∣₂ (pos 2))
      ∙ cong (fst h) (cong (pos 2 ℤ[ Stem.G 1 k ]·_) (sym (first-at-one k))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom (first k)) (1 , tt) (pos 2))
        ∙ pres1 (snd (first k)))
      ∙ pres1 (snd h)

-- Suspend all four representatives in a relation (f g) h = r u.
-- No stable-range assumption on the four spheres is needed.
module Triple (a b c d : ℕ) (f : S b →∙ S a) (g : S c →∙ S b)
  (h : S d →∙ S c) (u : S d →∙ S a) (r : ℤ)
  (base : ∣ (f ∘∙ g) ∘∙ h ∣₂ ≡ r ℤ[ π'Gr d (S a) ]· ∣ u ∣₂) where
  abstract
    suspend : (k : ℕ) →
      ∣ (raise b a k f ∘∙ raise c b k g) ∘∙ raise d c k h ∣₂ ≡
      r ℤ[ π'Gr (k + d) (S (k + a)) ]· ∣ raise d a k u ∣₂
    suspend zero = base
    suspend (suc k) = cong ∣_∣₂ (sym (
        suspend-composite-at (k + c) (k + d)
          (raise b a k f ∘∙ raise c b k g) (raise d c k h)
        ∙ cong (_∘∙ raise d c (suc k) h)
          (suspend-composite-at (k + b) (k + c) (raise b a k f) (raise c b k g))))
      ∙ cong (fst E) (suspend k) ∙ homPresℤ· E ∣ raise d a k u ∣₂ r
      where
      E : GroupHom (π'Gr (k + d) (S (k + a))) (π'Gr (suc (k + d)) (S (suc (k + a))))
      E = suspMapπ'Hom (k + d)

Nine = Stem.G 9 0
Ten = Stem.G 10 0
Eleven = Stem.G 11 0

right : GroupHom Nine Ten
right = compGroupHom (GroupEquiv→GroupHom (Stem.step 9 0)) (Right.by-η (S₊∙ 12) 18)

μη : Candidate → fst Ten
μη c = fst right (μ c)

-- Literal representatives on S¹¹. The marked chart on the truncated
-- spectrum supplies their coordinates, and its comparison is invertible.
ν³ σ·η² : fst Nine
ν³ = ∣ ν 6 ∘∙ (ν 9 ∘∙ ν 12) ∣₂
σ·η² = ∣ projection 2 ∘∙ (η 15 ∘∙ η 16) ∣₂

σ·ν : fst Ten
σ·ν = ∣ projection 3 ∘∙ ν 14 ∣₂

private
  module G = GroupStr (snd Ten)
  r = fst (from-base 9 0)

  abstract
    -- Re-anchor the suspended representatives midway so that the
    -- conversion checker need only compare short suspension chains.
    at-twelve : ∣ (η 9 ∘∙ η 10) ∘∙ η 11 ∣₂ ≡ pos 12 ℤ[ Stem.G 3 7 ]· ∣ ν 7 ∣₂
    at-twelve = Triple.suspend 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
      (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν) 7

    at-nineteen : ∣ (η 16 ∘∙ η 17) ∘∙ η 18 ∣₂ ≡ pos 12 ℤ[ Stem.G 3 14 ]· ∣ ν 14 ∣₂
    at-nineteen = Triple.suspend 11 12 13 14 (η 9) (η 10) (η 11) (ν 7) (pos 12) at-twelve 7

    cancel : (x y : fst Nine) → fst r x ≡ fst r y → x ≡ y
    cancel x y p = sym (retEq r x) ∙ cong (invEq r) p ∙ retEq r y

    suspend-cube : suspMap 19 (ν 6 ∘∙ (ν 9 ∘∙ ν 12)) ≡ ν 7 ∘∙ (ν 10 ∘∙ ν 13)
    suspend-cube = suspend-composite-at 13 19 (ν 6) (ν 9 ∘∙ ν 12)
      ∙ cong (ν 7 ∘∙_) (suspend-composite-at 16 19 (ν 9) (ν 12))

    suspend-sigma : suspMap 19 (projection 2 ∘∙ (η 15 ∘∙ η 16)) ≡
      projection 3 ∘∙ (η 16 ∘∙ η 17)
    suspend-sigma = suspend-composite-at 17 19 (projection 2) (η 15 ∘∙ η 16)
      ∙ cong (projection 3 ∘∙_) (suspend-composite-at 18 19 (η 15) (η 16))

abstract
  cube-axis : (c : Candidate) → fst (fst (stable c)) a₁ ≡ ν³
  cube-axis c = cancel _ ν³ (cube c)

  sigma-axis : (c : Candidate) → fst (fst (stable c)) a₂ ≡ σ·η²
  sigma-axis c = cancel _ σ·η² (sigma c)

  twice : (x : fst Nine) → pos 2 ℤ[ Ten ]· fst right x ≡ G.1g
  twice x = Right.twice (S₊∙ 12) 18 (fst (fst (Stem.step 9 0)) x)

  -- The innermost νη vanishes in stem four.
  cube-zero : fst right ν³ ≡ G.1g
  cube-zero = cong ∣_∣₂ (cong (_∘∙ η 18) suspend-cube
      ∙ ∘∙-assoc (ν 7) (ν 10 ∘∙ ν 13) (η 18)
      ∙ cong (ν 7 ∘∙_) (∘∙-assoc (ν 10) (ν 13) (η 18)))
    ∙ cong (fst h) (isContr→isProp (fourth-stem 12) ∣ ν 13 ∘∙ η 18 ∣₂ (1π' 22)) ∙ pres1 (snd h)
    where
    h : GroupHom (π'Gr 21 (S₊∙ 18)) Ten
    h = compGroupHom (π'∘∙Hom 21 (ν 10)) (π'∘∙Hom 21 (ν 7))

  -- In the other decomposable direction η³ is 12ν.
  sigma-cube : fst right σ·η² ≡ pos 12 ℤ[ Ten ]· σ·ν
  sigma-cube = cong ∣_∣₂ (cong (_∘∙ η 18) suspend-sigma
      ∙ ∘∙-assoc (projection 3) (η 16 ∘∙ η 17) (η 18))
    ∙ cong (fst h) at-nineteen
    ∙ homPresℤ· h ∣ ν 14 ∣₂ (pos 12)
    where
    h : GroupHom (π'Gr 21 (S₊∙ 19)) Ten
    h = π'∘∙Hom 21 (projection 3)

  sigma-nu-period : pos 24 ℤ[ Ten ]· σ·ν ≡ G.1g
  sigma-nu-period = multiply Ten σ·ν 2 12
    ∙ cong (pos 2 ℤ[ Ten ]·_) (sym sigma-cube) ∙ twice σ·η²

-- The image of the whole bracket ⟨η,2,8σ₂⟩ under any homomorphism
-- that kills ν³. The two displayed values need not be distinct.
module BracketImage {Y : Group₀} (h : GroupHom Nine Y)
  (kill : fst h ν³ ≡ GroupStr.1g (snd Y)) where
  private
    module H = GroupStr (snd Y)
    module C = GroupStr (snd C₂)
    one : fst C₂
    one = 1 , tt

  module Chart (c : Candidate) where
    private
      e = fst (stable c)
      g = compGroupHom (GroupEquiv→GroupHom (stable c)) h

      row : fst C₂ → fst Y
      row j = fst g (C.1g , j , one)

      abstract
        ignore-first : (i j : fst C₂) → fst g (i , j , one) ≡ row j
        ignore-first = ℤ/2-elim {A = λ i → (j : fst C₂) → fst g (i , j , one) ≡ row j}
          (λ _ → refl)
          (λ j → cong (λ k → fst g (one , k , one)) (sym (C.·IdL j))
            ∙ pres· (snd g) a₁ (C.1g , j , one)
            ∙ cong (H._· row j) (cong (fst h) (cube-axis c) ∙ kill)
            ∙ H.·IdL (row j))

        first-value : row C.1g ≡ fst h (μ c)
        first-value = cong (fst h) (third c)

        second-value : row one ≡ fst h σ·η² H.· fst h (μ c)
        second-value = pres· (snd g) a₂ a₃
          ∙ cong₂ H._·_ (cong (fst h) (sigma-axis c)) first-value

    abstract
      possible : (x : fst Nine) → Bracket.Member x →
        (fst h x ≡ fst h (μ c)) ⊎ (fst h x ≡ fst h σ·η² H.· fst h (μ c))
      possible x m = ℤ/2-elim {A = λ b → fst h x ≡ row b →
          (fst h x ≡ fst h (μ c)) ⊎ (fst h x ≡ fst h σ·η² H.· fst h (μ c))}
        (λ p → inl (p ∙ first-value)) (λ p → inr (p ∙ second-value)) j
        (cong (fst h) (sym (secEq e x))
          ∙ cong (λ k → fst g (i , j , k)) mark ∙ ignore-first i j)
        where
        v : fst P
        v = invEq e x
        i j : fst C₂
        i = fst v
        j = fst (snd v)
        mark : snd (snd v) ≡ one
        mark = transport (MooreToda.Chart.coordinates c v)
          (subst Bracket.Member (sym (secEq e x)) m)

      -- The first value is realized by μ c itself (MooreToda.contains).
      other : Σ[ x ∈ fst Nine ] (Bracket.Member x × (fst h x ≡ fst h σ·η² H.· fst h (μ c)))
      other = fst e (C.1g , one , one) ,
        transport (sym (MooreToda.Chart.coordinates c (C.1g , one , one))) refl , second-value

  abstract
    necessary : ((x y : fst Nine) → Bracket.Member x → Bracket.Member y →
      fst h x ≡ fst h y) → fst h σ·η² ≡ H.1g
    necessary agree = T.rec (H.is-set _ _) (λ c →
        let x , m , p = Chart.other c in
        GroupTheory.1gUniqueL Y (fst h (μ c)) (sym p ∙ agree x (μ c) m (MooreToda.contains c)))
      exists

  module Constant (kill' : fst h σ·η² ≡ H.1g) where
    abstract
      agrees : (c : Candidate) (x : fst Nine) → Bracket.Member x → fst h (μ c) ≡ fst h x
      agrees c x m = Sum.rec sym
        (λ p → sym (p ∙ cong (H._· fst h (μ c)) kill' ∙ H.·IdL _)) (Chart.possible c x m)

    private
      independent : (c d : Candidate) → fst h (μ c) ≡ fst h (μ d)
      independent c d = agrees c (μ d) (MooreToda.contains d)

    value : fst Y
    value = T.rec→Set H.is-set (λ c → fst h (μ c)) independent exists

    abstract
      computes : (c : Candidate) → value ≡ fst h (μ c)
      computes c = cong (T.rec→Set H.is-set (λ d → fst h (μ d)) independent)
        (T.squash₁ exists T.∣ c ∣₁)

      computes-member : (x : fst Nine) → Bracket.Member x → value ≡ fst h x
      computes-member x m = T.rec (H.is-set _ _) (λ c → computes c ∙ agrees c x m) exists

    -- The entire homomorphism in any marked ninth-stem chart.
    -- Translating a point of the zero plane by the third basis vector
    -- lands on the bracket, where the value is constant.
    module Plane (c : Candidate) where
      private
        e = fst (fst (stable c))
        g = compGroupHom (GroupEquiv→GroupHom (stable c)) h
        module F = GroupStr (snd P)

      read : fst C₂ → fst Y
      read = ℤ/2-elim {A = λ _ → fst Y} H.1g value

      abstract
        on-bracket : (i j : fst C₂) → fst g (i , j , (1 , tt)) ≡ value
        on-bracket i j = sym (computes-member _ (transport
          (sym (MooreToda.Chart.coordinates c (i , j , (1 , tt)))) refl))

        on-plane : (i j : fst C₂) → fst g (i , j , C.1g) ≡ H.1g
        on-plane i j = GroupTheory.1gUniqueL Y (fst g a₃)
          (sym (pres· (snd g) (i , j , C.1g) a₃)
            ∙ on-bracket (fst t) (fst (snd t)) ∙ sym (on-bracket C.1g C.1g))
          where
          t : fst P
          t = (i , j , C.1g) F.· a₃

        action : (v : fst P) → fst h (e v) ≡ read (snd (snd v))
        action (i , j , k) = ℤ/2-elim {A = λ b → fst g (i , j , b) ≡ read b}
          (on-plane i j) (on-bracket i j) k

        kernel : (value ≡ H.1g → Empty.⊥) → (v : fst P) →
          isInKer h (e v) ≡ (snd (snd v) ≡ C.1g)
        kernel nz v = hPropExt (H.is-set _ _) (C.is-set _ _)
          (λ p → detect (snd (snd v)) (sym (action v) ∙ p))
          (λ p → action v ∙ cong read p)
          where
          detect : (b : fst C₂) → read b ≡ H.1g → b ≡ C.1g
          detect = ℤ/2-elim {A = λ b → read b ≡ H.1g → b ≡ C.1g}
            (λ _ → refl) (λ q → Empty.rec (nz q))

-- The precise obstruction to constancy on the whole bracket is
-- 12σν = 0. No hypothesis is needed to compute the two alternatives.
module Eta = BracketImage right cube-zero

abstract
  obstruction : ((x y : fst Nine) → Bracket.Member x → Bracket.Member y →
    fst right x ≡ fst right y) → pos 12 ℤ[ Ten ]· σ·ν ≡ G.1g
  obstruction agree = sym sigma-cube ∙ Eta.necessary agree

module IfTwelve (p : pos 12 ℤ[ Ten ]· σ·ν ≡ G.1g) = Eta.Constant (sigma-cube ∙ p)

-- A second multiplication by η kills σν outright by νη = 0. Thus
-- μη² in stem eleven is already independent of the entire bracket.
again : GroupHom Ten Eleven
again = compGroupHom (GroupEquiv→GroupHom (Stem.step 10 0)) (Right.by-η (S₊∙ 13) 20)

by-η² : GroupHom Nine Eleven
by-η² = compGroupHom right again

private
  module J = GroupStr (snd Eleven)

abstract
  sigma-nu-zero : fst again σ·ν ≡ J.1g
  sigma-nu-zero = cong ∣_∣₂
      (cong (_∘∙ η 20) (suspend-composite-at 18 21 (projection 3) (ν 14))
      ∙ ∘∙-assoc (projection 4) (ν 15) (η 20))
    ∙ cong (fst h) (isContr→isProp (fourth-stem 14) ∣ ν 15 ∘∙ η 20 ∣₂ (1π' 24)) ∙ pres1 (snd h)
    where
    h : GroupHom (π'Gr 23 (S₊∙ 20)) Eleven
    h = π'∘∙Hom 23 (projection 4)

  sigma-fourth : fst by-η² σ·η² ≡ J.1g
  sigma-fourth = cong (fst again) sigma-cube ∙ homPresℤ· again σ·ν (pos 12)
    ∙ cong (pos 12 ℤ[ Eleven ]·_) sigma-nu-zero ∙ rUnitℤ· Eleven (pos 12)

  cube-square : fst by-η² ν³ ≡ J.1g
  cube-square = cong (fst again) cube-zero ∙ pres1 (snd again)

private
  module SquareImage = BracketImage by-η² cube-square
  module Canonical = SquareImage.Constant sigma-fourth

μη² : fst Eleven
μη² = Canonical.value

abstract
  μη²-computes : (c : Candidate) → μη² ≡ fst again (μη c)
  μη²-computes = Canonical.computes

  μη²-member : (x : fst Nine) → Bracket.Member x → μη² ≡ fst by-η² x
  μη²-member = Canonical.computes-member

  μη²-twice : pos 2 ℤ[ Eleven ]· μη² ≡ J.1g
  μη²-twice = T.rec (J.is-set _ _) (λ c → cong (pos 2 ℤ[ Eleven ]·_) (μη²-computes c)
    ∙ Right.twice (S₊∙ 13) 20 (fst (fst (Stem.step 10 0)) (μη c))) exists

  detection : (μη² ≡ J.1g → Empty.⊥) → (x : fst Nine) → Bracket.Member x →
    fst right x ≡ G.1g → Empty.⊥
  detection nz x m p = nz (μη²-member x m ∙ cong (fst again) p ∙ pres1 (snd again))

module EtaSquaredPlane = Canonical.Plane
