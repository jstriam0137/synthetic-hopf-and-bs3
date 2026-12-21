{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenResidue where

-- The two index-six subgroups have the same specified quotient. This
-- gives compatible exact sequences before any sixth root is selected.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero; Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; invGroupEquiv; GroupEquiv→GroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import EleventhDescent using (A; B; E₅)
open import ElevenStability using (Stable; stabilize)
open import ElevenSixths using (ω; SixthRoot; roots₆; stable; stable-mark; period; module OnFive; module OnSix)
import ElevenSixths as R
import ElevenRootChart as F
import ElevenComplete
import ElevenFive
import SixthSplitting
import SixthChoice
import CyclicSubgroup
import PeriodReflection
open IsGroupHom

C = ℤGroup/ 6

private
  cy = π'-comm 22 {A = S₊∙ 13}
  module S = Torsion Stable cy 6
  module N = Torsion Stable cy 84
  module Axis = CyclicSubgroup.Factor 4 83 503 refl Stable cy (pos 14 ℤ[ Stable ]· fst stabilize ω)

  opaque
    root-mark : (r : SixthRoot) →
      pos 84 ℤ[ Stable ]· fst stabilize (fst r) ≡ pos 14 ℤ[ Stable ]· fst stabilize ω
    root-mark (x , p) = multiply Stable (fst stabilize x) 14 6
      ∙ cong (pos 14 ℤ[ Stable ]·_) (sym (homPresℤ· stabilize x (pos 6)) ∙ cong (fst stabilize) p)

    extensions : T.∥ Axis.Extension ∥₁
    extensions = T.map (λ r → F.From.quotient r ,
      cong (pos 84 ℤ[ Stable ]·_) (F.From.mark r) ∙ root-mark r) roots₆

  module Marked = Axis.Marked extensions
  e = fst Marked.chart

  scale : GroupHom Stable S.group
  fst scale y = fst N.scale y , sym (multiply Stable y 6 84) ∙ ElevenComplete.period y
  snd scale = makeIsGroupHom λ x y → kerGroup≡ S.scale (pres· (snd N.scale) x y)

residue : GroupHom Stable C
residue = compGroupHom scale (GroupEquiv→GroupHom (invGroupEquiv Marked.chart))

on-five : GroupHom A C
on-five = compGroupHom stabilize residue

on-six : GroupHom B C
on-six = compGroupHom SixthSplitting.up residue

commutes : (x : fst A) → fst on-six (fst E₅ x) ≡ fst on-five x
commutes x = refl

opaque
  read : (x : fst Stable) → fst (fst e (fst residue x)) ≡ pos 84 ℤ[ Stable ]· x
  read x = cong fst (secEq e (fst scale x))

  mark : (r : SixthRoot) → fst on-five (fst r) ≡ fone
  mark r = cong (invEq e) (kerGroup≡ S.scale (root-mark r ∙ sym Marked.mark)) ∙ retEq e fone

  onto-five : isSurjective on-five
  onto-five i = T.map (λ r → pos (fst i) ℤ[ A ]· fst r ,
    homPresℤ· on-five (fst r) (pos (fst i)) ∙ cong (pos (fst i) ℤ[ C ]·_) (mark r)
      ∙ Chart.generates 5 C idGroupEquiv i) roots₆

  onto-six : isSurjective on-six
  onto-six i = T.map (λ { (x , p) → fst E₅ x , p }) (onto-five i)

  exact : (x : fst Stable) → isInKer residue x → Period 84 Stable x
  exact x p = sym (read x) ∙ cong (λ i → fst (fst e i)) p ∙ cong fst (pres1 (snd Marked.chart))

  zero : (x : fst Stable) → Period 84 Stable x → isInKer residue x
  zero x p = cong (invEq e) (kerGroup≡ S.scale p)
    ∙ pres1 (snd (invGroupEquiv Marked.chart))

private
  module P = PeriodReflection.Reflect (π'-comm 14 {A = S₊∙ 5}) cy stabilize
    ElevenFive.kernel 82 (λ k → subst (Period 84 A) (cong fst (OnFive.first k))
      (snd (fst (fst R.five) (k , fzero)))) stable ω period (sym stable-mark)
  module Q = PeriodReflection.Reflect (π'-comm 15 {A = S₊∙ 6}) cy SixthSplitting.up
    SixthChoice.Split.kernel 82 (λ k → subst (Period 84 B) (cong fst (OnSix.first k))
      (snd (fst (fst R.six) (k , fzero)))) stable (fst E₅ ω) (send {n = 84} E₅ ω period) (sym stable-mark)

opaque
  exact-five : (x : fst A) → isInKer on-five x → Period 84 A x
  exact-five x p = P.reflect x (exact (fst stabilize x) p)

  zero-five : (x : fst A) → Period 84 A x → isInKer on-five x
  zero-five x p = zero (fst stabilize x) (send {n = 84} stabilize x p)

  exact-six : (x : fst B) → isInKer on-six x → Period 84 B x
  exact-six x p = Q.reflect x (exact (fst SixthSplitting.up x) p)

  zero-six : (x : fst B) → Period 84 B x → isInKer on-six x
  zero-six x p = zero (fst SixthSplitting.up x) (send {n = 84} SixthSplitting.up x p)

-- An element lying over 1 suffices. Translate it by the enumerated
-- kernel until its sixth multiple is ω. Exactness ensures success.
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; idIso)
open import Cubical.Data.Sigma using (prodIso; discreteΣ)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·; discreteFin)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import KleinKernel using (Klein)

private
  module X = GroupStr (snd A)
  module Z = GroupStr (snd C)

  labels : Iso (fst (DirProd Klein (ℤGroup/ 84))) (Fin 336)
  labels = compIso (prodIso (Iso-Fin×Fin-Fin· {2} {2}) idIso) (Iso-Fin×Fin-Fin· {4} {84})

  small : Fin 336 ≃ fst R.Five.group
  small = compEquiv (invEquiv (isoToEquiv labels)) (fst R.five)

  opaque
    discrete : Discrete (fst A)
    discrete = T.rec isPropDiscrete (λ u →
      EquivPresDiscrete (fst u) (discreteΣ (discreteΣ discreteFin (λ _ → discreteFin))
        (λ _ → discreteFin))) ElevenFive.classified

UnitLift = Σ[ x ∈ fst A ] fst on-five x ≡ fone

opaque
  correct : UnitLift → SixthRoot
  correct (x , p) = (x X.· fst (fst match)) , snd match
    where
    test : fst R.Five.group → fst A
    test y = pos 6 ℤ[ A ]· (x X.· fst y)

    adjust : (r : SixthRoot) → Σ[ y ∈ fst R.Five.group ] test y ≡ ω
    adjust r = ((X.inv x X.· fst r) , exact-five _ (pres· (snd on-five) _ _
      ∙ cong₂ Z._·_ (presinv (snd on-five) x) (mark r ∙ sym p) ∙ Z.·InvL _)) ,
      cong (pos 6 ℤ[ A ]·_) (X.·Assoc _ _ _ ∙ cong (X._· fst r) (X.·InvR x) ∙ X.·IdL _) ∙ snd r

    match : Σ[ y ∈ fst R.Five.group ] test y ≡ ω
    match = SixthChoice.select {n = 336} small discrete test ω (T.map adjust roots₆)

module FromLift (l : UnitLift) = F.From (correct l)

-- The orientation of a primitive residue is irrelevant. Two tests
-- on the order of x avoid any mention of the quotient in the input.
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Fin.Base using (toℕ-injective)
import Cubical.Data.Empty as Empty

opaque
  normalize : (x : fst A) → ¬ Period 252 A x → ¬ Period 168 A x → UnitLift
  normalize x two three = cases (fst on-five x) refl
    where
    not-three : (i : Fin 6) → fst on-five x ≡ i → Period 3 C i → UnitLift
    not-three i p q = Empty.rec (two (multiply A x 84 3 ∙ exact-five _
      (homPresℤ· on-five x (pos 3) ∙ cong (pos 3 ℤ[ C ]·_) p ∙ q)))

    cases : (i : Fin 6) → fst on-five x ≡ i → UnitLift
    cases (0 , t) p = not-three (0 , t) p refl
    cases (1 , t) p = x , p ∙ toℕ-injective refl
    cases (2 , t) p = not-three (2 , t) p refl
    cases (3 , t) p = Empty.rec (three (multiply A x 84 2 ∙ exact-five _
      (homPresℤ· on-five x (pos 2) ∙ cong (pos 2 ℤ[ C ]·_) p)))
    cases (4 , t) p = not-three (4 , t) p refl
    cases (5 , t) p = X.inv x , presinv (snd on-five) x ∙ cong Z.inv p
    cases (6 , ())
