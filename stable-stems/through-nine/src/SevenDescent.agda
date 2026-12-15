{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenDescent where

-- The extra James coset on S⁷ comes from the generator of π₁₄(S⁷)
-- followed by η₁₄. Two suspensions of that generator are divisible by
-- two in π₁₆(S⁹), so this coset contributes nothing new on S⁹.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedEtaChain using (η₃)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableSecond using (second-stem; second-stem-at-one; eta-square-map)
open import StemSeven.Cyclic120 using (module Chart)
import StemSeven.EtaPre as Pre
import JamesExact
open import UnstableClient using (thirteen-six; fourteen-seven)
open import StableStems.SeventhRange using (seventh-stem)

upper : GroupHom (π'Gr 14 (S₊∙ 7)) (π'Gr 16 (S₊∙ 9))
upper = compGroupHom (suspMapπ'Hom {A = S₊∙ 7} 14) (suspMapπ'Hom {A = S₊∙ 8} 15)

lower : GroupHom (π'Gr 13 (S₊∙ 6)) (π'Gr 16 (S₊∙ 9))
lower = compGroupHom (suspMapπ'Hom {A = S₊∙ 6} 13) upper

private
  open IsGroupHom

  -- On spheres of dimension 3+k the ordinary marked η is η k.
  η : (k : ℕ) → S₊∙ (4 + k) →∙ S₊∙ (3 + k)
  η 0 = η₃
  η (suc k) = suspMap (3 + k) (η k)

  abstract
    square : (k : ℕ) → eta-square-map k ≡ η (suc k) ∘∙ η (suc (suc k))
    square 0 = refl
    square (suc k) = cong (suspMap (5 + k)) (square k)
      ∙ suspend-composite-at (4 + k) (5 + k) (η (suc k)) (η (suc (suc k)))

    two : {G : Group₀} (e : GroupEquiv (ℤGroup/ 2) G) (a : fst G) →
      fst (fst e) (1 , tt) ≡ a → (x : fst G) →
      (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ a)
    two {G} e a p x = subst (λ y → (y ≡ GroupStr.1g (snd G)) ⊎ (y ≡ a)) (secEq (fst e) x)
      (ℤ/2-elim {A = λ j → (fst (fst e) j ≡ GroupStr.1g (snd G)) ⊎ (fst (fst e) j ≡ a)}
        (inl (pres1 (snd e))) (inr p) (invEq (fst e) x))

  G₆ = π'Gr 12 (S₊∙ 6)
  G₇ = π'Gr 13 (S₊∙ 7)
  G₉ = π'Gr 15 (S₊∙ 9)
  E = suspMapπ'Hom {A = S₊∙ 6} 12
  EE = compGroupHom (suspMapπ'Hom {A = S₊∙ 7} 13) (suspMapπ'Hom {A = S₊∙ 8} 14)
  right = Pre.With.At.by (η 12) (S₊∙ 9)
  module Order = Chart 1 (π'Gr 16 (S₊∙ 16)) (first 13)

  abstract
    twice : (x : fst G₉) → pos 2 ℤ[ π'Gr 16 (S₊∙ 9) ]· fst right x ≡ 1π' 17
    twice = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      sym (homPresℤ· (π'∘∙Hom 16 f) ∣ η 13 ∣₂ (pos 2))
      ∙ cong (fst (π'∘∙Hom 16 f)) (Order.period ∣ η 13 ∣₂)
      ∙ pres1 (snd (π'∘∙Hom 16 f))

    suspend : (x : fst G₇) → fst upper (ST.map (_∘∙ η 11) x) ≡ fst right (fst EE x)
    suspend = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ∣_∣₂ (cong (suspMap 15) (suspend-composite-at 13 14 f (η 11))
        ∙ suspend-composite-at 14 15 (suspMap 13 f) (η 12))

  module Arithmetic (six : GroupEquiv (ℤGroup/ 60) G₆) (seven : GroupEquiv (ℤGroup/ 120) G₇)
    (nine : GroupEquiv (ℤGroup/ 240) G₉) where
    module A = Chart 59 G₆ six
    module B = Chart 119 G₇ seven
    module C = Chart 239 G₉ nine
    σ′ = B.generator

    abstract
      missed : (x : fst G₆) → fst E x ≡ σ′ → Empty.⊥
      missed x p = snotz (B.detect 60 (cong (pos 60 ℤ[ G₇ ]·_) (sym p)
        ∙ sym (homPresℤ· E x (pos 60)) ∙ cong (fst E) (A.period x) ∙ pres1 (snd E)))

      vanishes : (x : fst G₇) → fst upper (ST.map (_∘∙ η 11) x) ≡ 1π' 17
      vanishes x = suspend x ∙ cong (fst right) (sym (snd even))
        ∙ homPresℤ· right (fst even) (pos 2) ∙ twice (fst even)
        where
        even : Σ[ y ∈ fst G₉ ] pos 2 ℤ[ G₉ ]· y ≡ fst EE x
        even = C.divide 119 2 refl (fst EE x) (sym (homPresℤ· EE x (pos 120))
          ∙ cong (fst EE) (B.period x) ∙ pres1 (snd EE))

  module R = Arithmetic thirteen-six fourteen-seven (seventh-stem 0)
  module J = JamesExact.On 4
  module L = J.Degree 12
  module U = J.Degree 13
  P = π'∘∙Hom 12 J.project
  Q = π'∘∙Hom 13 J.project
  read = compGroupHom U.realize upper
  module B = GroupStr (snd (π'Gr 13 J.cf))
  module D = GroupStr (snd (π'Gr 13 (S₊∙ 12)))
  module T = GroupStr (snd (π'Gr 16 (S₊∙ 9)))

  james : GroupEquiv (π'Gr 13 J.cf) (π'Gr 14 (S₊∙ 7))
  james = U.equivalence (2 , refl)

  -- Exactness forces the projection of a lift of σ′ to be η₁₂.
  module Preimage (v : π' 13 J.cf) (p : fst L.realize v ≡ R.σ′) where
    u : π' 14 J.cf
    u = ST.map (_∘∙ η 10) v

    abstract
      hit : fst P v ≡ ∣ η 9 ∣₂
      hit = Sum.rec absent (λ e → e) (two (first 9) ∣ η 9 ∣₂ (first-at-one 9) (fst P v))
        where
        absent : fst P v ≡ 1π' 13 → fst P v ≡ ∣ η 9 ∣₂
        absent e = Empty.rec (PT.rec Empty.isProp⊥ (λ { (a , h) →
          R.missed a (sym (L.realize-bottom a) ∙ cong (fst L.realize) h ∙ p) })
          (L.exact (3 , refl) v e))

      column : fst Q u ≡ ∣ eta-square-map 8 ∣₂
      column = Pre.With.commute (η 9) J.project v
        ∙ cong (ST.map (_∘∙ η 10)) hit ∙ cong ∣_∣₂ (sym (square 8))

      represents : fst U.realize u ≡ ST.map (_∘∙ η 11) R.σ′
      represents = commute v ∙ cong (ST.map (_∘∙ η 11)) p
        where
        commute : (x : π' 13 J.cf) → fst U.realize (ST.map (_∘∙ η 10) x)
          ≡ ST.map (_∘∙ η 11) (fst L.realize x)
        commute = ST.elim (λ _ → ST.isSetPathImplicit) λ f → J.natural 13 12 f (η 10)

      zero : fst read u ≡ T.1g
      zero = cong (fst upper) represents ∙ R.vanishes R.σ′

      reads : fst Q (invEq (fst james) (ST.map (_∘∙ η 11) R.σ′)) ≡ ∣ eta-square-map 8 ∣₂
      reads = cong (fst Q) (cong (invEq (fst james)) (sym represents)
        ∙ retEq (fst james) u) ∙ column

      kernel : (x : π' 14 J.cf) → isInKer Q x → isInIm lower (fst read x)
      kernel x e = PT.map (λ { (a , h) → a ,
        cong (fst upper) (sym (U.realize-bottom a) ∙ cong (fst U.realize) h) })
        (U.exact (2 , refl) x e)

      -- If the projection is η², subtract u before applying exactness.
      subtract : (x : π' 14 J.cf) → fst Q x ≡ ∣ eta-square-map 8 ∣₂ → isInIm lower (fst read x)
      subtract x e = PT.map (λ { (a , h) → a , h ∙ same }) (kernel y kill)
        where
        y : π' 14 J.cf
        y = x B.· B.inv u
        kill : fst Q y ≡ D.1g
        kill = pres· (snd Q) x (B.inv u)
          ∙ cong (fst Q x D.·_) (presinv (snd Q) u ∙ cong D.inv (column ∙ sym e))
          ∙ D.·InvR _
        same : fst read y ≡ fst read x
        same = pres· (snd read) x (B.inv u)
          ∙ cong (fst read x T.·_) (presinv (snd read) u ∙ cong T.inv zero
            ∙ GroupTheory.inv1g (π'Gr 16 (S₊∙ 9))) ∙ T.·IdR _

      reduce : (x : π' 14 J.cf) → isInIm lower (fst read x)
      reduce x = Sum.rec (kernel x) (subtract x)
        (two (second-stem 8) ∣ eta-square-map 8 ∣₂ (second-stem-at-one 8) (fst Q x))

-- σ′η₁₄ is nonzero before stabilization. Its first suspension
-- will generate the kernel of E₈.
extra : π' 15 (S₊∙ 7)
extra = ST.map (_∘∙ η 11) R.σ′

-- Project to the top cell of J₂(S⁶) and read the η² coordinate.
detect : GroupHom (π'Gr 14 (S₊∙ 7)) (ℤGroup/ 2)
detect = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv james))
  (compGroupHom Q (GroupEquiv→GroupHom (invGroupEquiv (second-stem 8))))

abstract
  detect-extra : fst detect extra ≡ (1 , tt)
  detect-extra = PT.rec (GroupStr.is-set (snd (ℤGroup/ 2)) _ _) (λ { (v , p) →
    cong (invEq (fst (second-stem 8))) (Preimage.reads v p ∙ sym (second-stem-at-one 8))
      ∙ retEq (fst (second-stem 8)) (1 , tt) }) (L.onto (4 , refl) R.σ′)

  extra-nonzero : ¬ (extra ≡ 1π' 15)
  extra-nonzero z = fzero≠fone {k = 0} (sym (pres1 (snd detect))
    ∙ cong (fst detect) (sym z) ∙ detect-extra)

  extra-killed : isInKer upper extra
  extra-killed = R.vanishes R.σ′

  descent : (x : π' 15 (S₊∙ 7)) → isInIm lower (fst upper x)
  descent x = PT.rec2 PT.squash₁ (λ { (v , p) (w , q) →
    PT.map (λ { (a , h) → a , h ∙ cong (fst upper) q }) (Preimage.reduce v p w) })
    (L.onto (4 , refl) R.σ′) (U.onto (3 , refl) x)
