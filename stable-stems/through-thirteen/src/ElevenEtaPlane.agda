{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaPlane where

-- The two unstable kernel classes account for exactly the plane
-- annihilated by η² in the ninth stem. In the marked basis of
-- NineClassification their columns are (0,1,0) and (1,1,0).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as T
open import MuClassification using (C₂; Candidate; exists)
open import MuProduct using (Nine; Eleven; by-η²; module EtaSquaredPlane)
open import NineClassification using (stable)
open import EleventhDescent using (A)
open import ElevenFive using (kernel; first-class; second-class)
open import ElevenStability using (stabilize; Stable)
open import KleinKernel using (Klein)
module Marks where
  -- The two unstable summands of π₁₆(S⁵) map isomorphically to the
  -- product plane in stem nine. In the unsheared basis the columns
  -- are (1,1,0) and (0,1,0), independently of the choice of μ.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (retEq)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import EleventhDescent using (A)
  open import ElevenIntegral using (H)
  open import BinaryJamesFour using (E)
  open import MuClassification using (Candidate)
  open import MuProduct using (Nine)
  open import UnstableClient using (quaternionic)
  open import NineProducts using (by-η; sum; complex)
  open import SplitKernel using (a₁)
  open import NineQuotient using (at-eleven)
  import NineWhitehead as N
  import SevenDescent as D
  import EtaTop as Q
  open import SuspensionComposition using (iterate)
  import PrimaryEpsilon
  import PrimaryStable
  import ElevenFive
  import ElevenEtaAxis
  import ElevenToNine
  import NineSplitting
  open IsGroupHom

  r : GroupHom A Nine
  r = compGroupHom ElevenToNine.read (GroupEquiv→GroupHom NineSplitting.stable)

  private
    module U = GroupStr (snd H)

    opaque
      reads : (v : fst Q.B) → fst Q.read (fst Q.post v) ≡ fst D.upper v
      reads v = cong (fst Q.read) (sym (cong (fst Q.post v U.·_) (pres1 (snd Q.E₃)) ∙ U.·IdR _))
        ∙ cong (fst D.upper) (cong fst (retEq (fst (quaternionic 13)) (v , 1π' 14)))

      axis : (v : fst Q.B) →
        fst r (fst E (fst Q.post v)) ≡ fst by-η (fst N.W.E (fst D.upper v))
      axis v = ElevenEtaAxis.on-susp (fst Q.post v) ∙ cong (fst by-η) (cong (fst N.W.E) (reads v))

  opaque
    first : (c : Candidate) → fst r ElevenFive.first-class ≡
      fst (fst (at-eleven c)) ((1 , tt) , (1 , tt) , (0 , tt))
    first c = axis N.bottom ∙ cong (fst by-η) (cong (fst N.W.E) N.desuspend ∙ N.agree ∙ N.L.E-ση)
      ∙ GroupTheory.·CancelL Nine (fst (fst (at-eleven c)) a₁)
        (sym (sum c) ∙ pres· (snd (at-eleven c)) a₁ ((1 , tt) , (1 , tt) , (0 , tt)))

    second : (c : Candidate) → fst r ElevenFive.second-class ≡
      fst (fst (at-eleven c)) ((0 , tt) , (1 , tt) , (0 , tt))
    second c = axis (fst (iterate 13 5 1) PrimaryEpsilon.ε₆)
      ∙ cong (fst by-η) PrimaryStable.generator ∙ sym (complex c)

open Marks public using (r)
open IsGroupHom

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd Stable)
  module N = GroupStr (snd Nine)
  module F = GroupStr (snd C₂)
  u v : fst Klein
  u = fone , fzero
  v = fzero , fone

shift : GroupHom Klein A
fst shift k = fst (fst (fst kernel) k)
snd shift = makeIsGroupHom λ i j → cong fst (pres· (snd kernel) i j)

killed : (k : fst Klein) → isInKer stabilize (fst shift k)
killed k = snd (fst (fst kernel) k)

private
  h = compGroupHom shift r
  opaque
    left : fst shift u ≡ first-class
    left = X.·IdR _ ∙ X.·IdR first-class

    right : fst shift v ≡ second-class
    right = X.·IdL _ ∙ X.·IdR second-class

    twice : (x : fst C₂) → x F.· x ≡ fzero
    twice = ℤ/2-elim {A = λ x → x F.· x ≡ fzero} refl refl

module Plane (c : Candidate) where
  private
    e = fst (stable c)
    P : fst C₂ → fst C₂ → Type₀
    P i j = fst h (i , j) ≡ fst e (j , i F.· j , fzero)
    opaque
      first : P fone fzero
      first = cong (fst r) left ∙ Marks.first c

      second : P fzero fone
      second = cong (fst r) right ∙ Marks.second c

      both : P fone fone
      both = pres· (snd h) u v ∙ cong₂ N._·_ first second
        ∙ sym (pres· (snd (stable c)) (fzero , fone , fzero) (fone , fone , fzero))

  opaque
    action : (i j : fst C₂) → P i j
    action i j = ℤ/2-elim {A = λ t → P t j}
      (ℤ/2-elim {A = P fzero} (pres1 (snd h) ∙ sym (pres1 (snd (stable c)))) second j)
      (ℤ/2-elim {A = P fone} first both j) i

    injective : isInjective h
    injective (i , j) p = ≡-× (sym (F.·IdR i) ∙ cong (i F.·_) (sym z) ∙ cong (λ t → fst (snd t)) q) z
      where
      q : Path (fst C₂ × fst C₂ × fst C₂) (j , i F.· j , fzero) (fzero , fzero , fzero)
      q = sym (retEq e (j , i F.· j , fzero)) ∙ cong (invEq e)
        (sym (action i j) ∙ p ∙ sym (pres1 (snd (stable c)))) ∙ retEq e (fzero , fzero , fzero)
      z : j ≡ fzero
      z = cong fst q

    realize : (i j : fst C₂) → fst h (j F.· i , i) ≡ fst e (i , j , fzero)
    realize i j = action (j F.· i) i ∙ cong (λ k → fst e (i , k , fzero))
      (sym (F.·Assoc j i i) ∙ cong (j F.·_) (twice i) ∙ F.·IdR j)

opaque
  joint : (x y : fst A) → fst stabilize x ≡ fst stabilize y → fst r x ≡ fst r y → x ≡ y
  joint x y p q = GroupTheory.·CancelR A (X.inv y) (vanish ∙ sym (X.·InvR y))
    where
    a : fst A
    a = x X.· X.inv y
    s : isInKer stabilize a
    s = pres· (snd stabilize) x (X.inv y) ∙ cong₂ Y._·_ p (presinv (snd stabilize) y) ∙ Y.·InvR _
    t : isInKer r a
    t = pres· (snd r) x (X.inv y) ∙ cong₂ N._·_ q (presinv (snd r) y) ∙ N.·InvR _
    k : fst Klein
    k = invEq (fst kernel) (a , s)
    g : fst shift k ≡ a
    g = cong fst (secEq (fst kernel) (a , s))
    vanish : a ≡ X.1g
    vanish = sym g ∙ cong (fst shift) (T.rec (GroupStr.is-set (snd Klein) _ _)
      (λ c → Plane.injective c k (cong (fst r) g ∙ t)) exists) ∙ pres1 (snd shift)
