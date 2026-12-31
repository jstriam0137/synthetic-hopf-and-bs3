{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InvolutionCorrection where

-- Normalize a coset by removing its image under a cyclic
-- involution detector. This works even if the group supplying
-- the ambiguity has a kernel in the ambient group.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import ThreeByThree using (Period)
open import ChosenCharts using (C)
import CyclicInvolutionMatch
open IsGroupHom

module Along {V G : Group₀} (p : GroupHom V G) (n d : ℕ) (size : 2 · d ≡ suc n)
    (q : GroupHom G (C (suc n))) (bit : (x : fst G) → Period 2 (C (suc n)) (fst q x))
    (w : fst V) (live : ¬ isInKer (compGroupHom p q) w)
    (zero : (v : fst V) → isInKer (compGroupHom p q) v → isInKer p v) where
  private
    module A = GroupStr (snd V)
    module B = GroupStr (snd G)
    module U = GroupStr (snd (C (suc n)))
    module R = GroupTheory (C (suc n))
    module K = CyclicInvolutionMatch.At n idGroupEquiv d size

    abstract
      adjust : (x : fst G) → Σ[ u ∈ fst V ] isInKer q (x B.· fst p u)
      adjust x with discreteFin (fst q x) U.1g
      ... | yes e = A.1g , cong (fst q) (cong (x B.·_) (pres1 (snd p)) ∙ B.·IdR x) ∙ e
      ... | no h = w , pres· (snd q) _ _
        ∙ cong (U._· fst q (fst p w)) (K.unique _ _ (bit x) (bit (fst p w)) h live)
        ∙ cong (fst q (fst p w) U.·_) (sym (U.·IdR _)) ∙ bit (fst p w)

  shift : fst G → fst V
  shift x = fst (adjust x)

  normalize : fst G → fst G
  normalize x = x B.· fst p (shift x)

  abstract
    clean : (x : fst G) → isInKer q (normalize x)
    clean x = snd (adjust x)

    independent : (x y : fst G) (v : fst V) → x B.· fst p v ≡ y →
      normalize x ≡ normalize y
    independent x y v e = sym (B.·IdR _) ∙ cong (normalize x B.·_) (sym (zero a killed)) ∙ path
      where
      a : fst V
      a = A.inv (shift x) A.· (v A.· shift y)
      path : normalize x B.· fst p a ≡ normalize y
      path = cong (normalize x B.·_) (pres· (snd p) (A.inv (shift x)) _
        ∙ cong₂ B._·_ (presinv (snd p) _) (pres· (snd p) _ _))
        ∙ B.·Assoc _ _ _ ∙ cong (B._· (fst p v B.· fst p (shift y)))
          (sym (B.·Assoc _ _ _) ∙ cong (x B.·_) (B.·InvR _) ∙ B.·IdR _)
        ∙ B.·Assoc _ _ _ ∙ cong (B._· fst p (shift y)) e
      killed : isInKer (compGroupHom p q) a
      killed = R.·CancelL (fst q (normalize x))
        (sym (pres· (snd q) (normalize x) (fst p a)) ∙ cong (fst q) path ∙ clean y
          ∙ sym (clean x) ∙ sym (U.·IdR _))

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import ChosenCharts using (_⊕_)
open import ThreeByThree using (send)
open import DyadicPowers using (dyadic; natural)

record Detector (G : Group₀) (v : fst G) : Type₀ where
  constructor with-projection
  field
    r : GroupHom G (C 8)
    small : (x : fst G) → Period 2 (C 8) (fst r x)
    live : ¬ isInKer r v

-- A convenient source of such a detector is the long axis in
-- a specified decomposition C₈ ⊕ C₂ of the target.
module Coordinate {X Y G : Group₀} (p : GroupHom X Y) (e : GroupEquiv (C 8 ⊕ C 2) Y)
    (x : fst X) (mark : fst (fst e) (fone , fzero) ≡ fst p x)
    (f : GroupHom G X) (two : (z : fst G) → Period 2 X (fst f z))
    (v : fst G) (l : fst f v ≡ dyadic X 2 x) where
  private
    project : GroupHom (C 8 ⊕ C 2) (C 8)
    project = fst , makeIsGroupHom (λ _ _ → refl)
    component = compGroupHom p (compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) project)
  r = compGroupHom f component
  abstract
    small : (z : fst G) → Period 2 (C 8) (fst r z)
    small z = send {n = 2} component (fst f z) (two z)

    value : fst r v ≡ dyadic (C 8) 2 fone
    value = cong (fst component) l ∙ natural component 2 x
      ∙ cong (dyadic (C 8) 2) (cong fst
        (cong (invEq (fst e)) (sym mark) ∙ retEq (fst e) (fone , fzero)))

    live : ¬ isInKer r v
    live h = snotz (cong fst (sym value ∙ h))

    detector : Detector G v
    detector = with-projection r small live

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Data.Sigma using (discreteΣ)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import KernelLabels using (widen)
import ProductInvolution

-- If the source is C₈ ⊕ C₂ at two, its involutions have only
-- one possible nonzero image once the long midpoint vanishes.
module Image {X B : Group₀} (c : Comm X)
    (e : GroupEquiv (C 8 ⊕ C 2) (Torsion.group X c 8))
    (z v : fst X) (t : Period 2 X v)
    (first : fst (fst (fst e) (fone , fzero)) ≡ z)
    (second : fst (fst (fst e) (fzero , fone)) ≡ v)
    (fourth : ¬ Period 4 X z)
    (E : GroupHom X B) (suspends : isInKer E (pos 4 ℤ[ X ]· z))
    (d : Detector B (fst E v)) where
  open Detector d public
  V = Torsion.group X c 2
  incl : GroupHom V X
  incl = fst , makeIsGroupHom (λ _ _ → refl)
  action = compGroupHom incl E
  private
    module Eight = Torsion X c 8
    disc : Discrete (fst Eight.group)
    disc = EquivPresDiscrete (fst e) (discreteΣ discreteFin (λ _ → discreteFin))
    w : fst V
    w = v , t
    q = compGroupHom E r
    module Check = ProductInvolution.At.Within 6 4 refl c 8 e q z v
      first second (cong (fst r) suspends ∙ pres1 (snd r)) live fourth

    abstract
      zero : (u : fst V) → isInKer q (fst u) → isInKer action u
      zero (x , m) p with disc (x , widen X 1 3 (2 , refl) x m) (GroupStr.1g (snd Eight.group))
      ... | yes a = cong (fst E) (cong fst a) ∙ pres1 (snd E)
      ... | no h = cong (fst E) (Check.identify x (widen X 1 3 (2 , refl) x m) m p
        (λ j → h (kerGroup≡ Eight.scale j))) ∙ suspends

  open Along action 7 4 refl r small w live zero public

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec; isPropDec)
import Cubical.HITs.PropositionalTruncation as T
open import DyadicPowers using (dyadic)
open import StemThree.TwoPrimaryReadout using (multiply)

-- In the image C₄ ⊕ C₂, any nonzero double of an element
-- of period four coincides with the long midpoint if a detector
-- kills all doubles and is nonzero on the short axis.
module Repair {X B Y : Group₀} (c : Comm B) (E : GroupHom X B)
    (z : fst X) (period : Period 4 B (fst E z)) (large : ¬ Period 2 B (fst E z))
    (h : GroupHom (C 4 ⊕ C 2) B) (mono : isInjective h)
    (first : fst h (fone , fzero) ≡ fst E z)
    (read : GroupHom B Y) (off : (x : fst B) → isInKer read (dyadic B 1 x))
    (seen : ¬ isInKer read (fst h (fzero , fone)))
    (selected : fst B) (short : Period 4 B selected) (outside : ¬ isInIm E selected)
    (double : isInIm h (pos 2 ℤ[ B ]· selected)) where
  private
    module A = GroupStr (snd X)
    module H = GroupStr (snd B)
    a = fst E z
    p = Torsion.scale B c 2
    doubles : (u : fst B) → fst p u ≡ dyadic B 1 u
    doubles u = cong (u H.·_) (H.·IdR _)
    module M = ProductInvolution.At 2 2 refl
    module Test = M.Along h mono read
      (cong (fst read) (cong (fst p) first ∙ doubles a) ∙ off a)
      seen (λ t → large (cong (fst p) (sym first) ∙ t))

    abstract
      fix : ¬ Period 2 B selected → fst p selected ≡ fst p a
      fix nz = T.rec (H.is-set _ _) (λ { (v , t) → sym t ∙ Test.identify v
        (cong (fst p) t ∙ sym (multiply B selected 2 2) ∙ short)
        (cong (fst read) (t ∙ doubles selected) ∙ off selected)
        (λ j → nz (sym t ∙ j)) ∙ cong (fst p) first }) double

      dec : Dec (Period 2 B selected)
      dec = T.rec (isPropDec (H.is-set _ _)) (λ { (v , t) → step v t }) double
        where
        disc : Discrete (fst M.G)
        disc = discreteΣ discreteFin (λ _ → discreteFin)
        step : (v : fst M.G) → fst h v ≡ fst p selected → Dec (Period 2 B selected)
        step v t with disc v (GroupStr.1g (snd M.G))
        ... | yes e = yes (sym t ∙ cong (fst h) e ∙ pres1 (snd h))
        ... | no u = no (λ q → u (mono v (t ∙ q)))

      choose : Σ[ x ∈ fst B ] Period 2 B x × (¬ isInIm E x) ×
        (Σ[ v ∈ fst X ] selected H.· fst E v ≡ x)
      choose with dec
      ... | yes e = selected , e , outside , A.1g ,
        cong (selected H.·_) (pres1 (snd E)) ∙ H.·IdR selected
      ... | no nz = selected H.· a , pres· (snd p) selected a ∙ cong (H._· fst p a) (fix nz)
          ∙ cong (fst p a H.·_) (sym (H.·IdR _)) ∙ sym (multiply B a 2 2) ∙ period ,
          (λ m → outside (T.map (λ { (u , l) → u A.· A.inv z ,
            pres· (snd E) u (A.inv z) ∙ cong₂ H._·_ l (presinv (snd E) z)
            ∙ sym (H.·Assoc _ _ _) ∙ cong (selected H.·_) (H.·InvR _) ∙ H.·IdR _ }) m)) , z , refl

  generator : fst B
  generator = fst choose
  abstract
    order : Period 2 B generator
    order = fst (snd choose)

    separate : ¬ isInIm E generator
    separate = fst (snd (snd choose))

    correction : Σ[ v ∈ fst X ] selected H.· fst E v ≡ generator
    correction = snd (snd (snd choose))
