{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripleBottom where

-- A single order-fifteen class survives the two suspensions at S³.
-- The cardinality bound on π₁₀(S³) is used only in the upper bound.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int using (ℤ; pos; abs; ·rCancel)
open import Cubical.Data.Nat using (ℕ; snotz; ·-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesInteger using (G; number; bottom; project-hom; vanishes)
open import StemSeven.OddKernel using (Source; module U)
open import StemSeven.PrimePieces using (Odd)
open import StemSeven.Lower using (Upper)
open import StemSeven.Residues using (reduce)
open import StemSeven.FromThree using (S; Fifteen)
open import StemSeven.JamesCoefficient using (absolute)
import StemSeven.JamesCoordinates as Coord
import StemSeven.JamesAttaching as Attach
import StemSeven.JamesKernel as K
import StemSeven.JamesBound as B
import StemSeven.JamesTop as Top
import StemSeven.BottomKernel as Relative
import StemSeven.JamesResidual as R

private
  module H = GroupStr (snd S)
  open IsGroupHom

OddThree : Type₀
OddThree = Σ[ a ∈ fst S ] (pos 15 ℤ[ S ]· a ≡ H.1g)
  × (¬ pos 5 ℤ[ S ]· a ≡ H.1g) × (¬ pos 3 ℤ[ S ]· a ≡ H.1g)

abstract
  small : Fifteen → Bound 15 (fst S)
  small i n g = T.∣ (λ x → invEq (fst i) (g x)) ,
    (λ x y p → sym (secEq (fst i) (g x)) ∙ cong (fst (fst i)) p ∙ secEq (fst i) (g y)) ∣₁

  witness : Fifteen → OddThree
  witness i = a , period , (λ r → snotz (apart 5 r)) , (λ r → snotz (apart 3 r))
    where
    pick : Fin 15
    pick = 1 , tt
    j : GroupHom (ℤGroup/ 15) S
    j = GroupEquiv→GroupHom i
    a : fst S
    a = fst j pick
    apart : (n : ℕ) → pos n ℤ[ S ]· a ≡ H.1g → fst (pos n ℤ[ ℤGroup/ 15 ]· pick) ≡ 0
    apart n r = cong fst (sym (retEq (fst i) _) ∙ cong (invEq (fst i))
      (homPresℤ· j pick (pos n) ∙ r ∙ sym (pres1 (snd j))) ∙ retEq (fst i) (0 , tt))
    period : pos 15 ℤ[ S ]· a ≡ H.1g
    period = sym (homPresℤ· j pick (pos 15)) ∙ cong (fst j)
      (toℕ-injective {k = 15} (reduce 14 pick 15)) ∙ pres1 (snd j)

  -- On elements killed by fifteen, multiplication by eight undoes doubling.
  cancel : (v : fst S) → pos 15 ℤ[ S ]· v ≡ H.1g → pos 2 ℤ[ S ]· v ≡ H.1g → v ≡ H.1g
  cancel v period twice = sym (cong (v H.·_) period ∙ H.·IdR v)
    ∙ multiply S v 8 2 ∙ cong (pos 8 ℤ[ S ]·_) twice ∙ rUnitℤ· S (pos 8)

module On (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7))) where
  module C = Coord.On q s 9
  E : GroupHom S Source
  E = compGroupHom C.E B.Four.suspension
  point = fst (Attach.unique e)
  coefficient = fst number (fst point)
  private
    nz : ¬ coefficient ≡ pos 0
    nz z = snotz (sym (absolute point) ∙ cong abs z)
    T₂ = π'Gr 10 Top.J₂.stage
    p = fst point

    abstract
      retract : (v : fst Relative.X) (k : ℤ)
        → k ℤ[ T₂ ]· K.generator ≡ fst B.Four.bottom v
        → isInKer bottom v
      retract v k path = sym equality ∙ cong (_ℤ[ G ]· p) zero
        where
        equality : k ℤ[ G ]· p ≡ fst bottom v
        equality = isInjective→isMono project-hom (K.project-injective e)
          (homPresℤ· project-hom p k ∙ cong (k ℤ[ T₂ ]·_) (K.over point)
            ∙ path ∙ sym (K.on-bottom v))
        zero : k ≡ pos 0
        zero = ·rCancel coefficient k (pos 0)
          (ℤ·≡· k coefficient ∙ sym (homPresℤ· number p k)
            ∙ cong (fst number) equality ∙ vanishes _ T.∣ v , refl ∣₁
            ∙ sym (ℤ·≡· (pos 0) coefficient)) nz

      bottom-kernel : (v : fst Relative.X) → isInKer B.Four.suspension v → isInKer bottom v
      bottom-kernel v killed = T.rec (GroupStr.is-set (snd G) _ _)
        (λ { (k , path) → retract v k path })
        (K.span (fst B.Four.bottom v) (Top.Real.realize-bottom v ∙ killed))

  abstract
    kernel : (z : fst S) → isInKer E z → pos 2 ℤ[ S ]· z ≡ H.1g
    kernel z null = C.injective _ (cong (fst C.∂)
      (homPresℤ· C.E z (pos 2) ∙ Relative.twice _ (bottom-kernel (fst C.E z) null))
      ∙ pres1 (snd C.∂))

    survives : OddThree → Odd
    survives (a , period , by-three , by-five) = fst E a ,
      (sym (homPresℤ· E a (pos 15)) ∙ cong (fst E) period ∙ pres1 (snd E)) ,
      (λ r → by-three (reflects 5 r)) , (λ r → by-five (reflects 3 r))
      where
      reflects : (n : ℕ) → pos n ℤ[ Source ]· fst E a ≡ U.1g → pos n ℤ[ S ]· a ≡ H.1g
      reflects n r = cancel _ (sym (multiply S a 15 n) ∙ cong (λ k → pos k ℤ[ S ]· a) (·-comm 15 n)
        ∙ multiply S a n 15
        ∙ cong (pos n ℤ[ S ]·_) period ∙ rUnitℤ· S (pos n))
        (kernel _ (homPresℤ· E a (pos n) ∙ r))


    odd : Fifteen → Odd
    odd i = survives (witness i)

    upper : R.TwoCosets → Bound 15 (π' 10 (S₊∙ 3)) → Upper
    upper two lower = R.from-four two (R.On.from-three q s lower (λ x →
      cong (fst (R.On.after-post q)) (isContr→isProp e x (1π' 11))
        ∙ pres1 (snd (R.On.after-post q))))
