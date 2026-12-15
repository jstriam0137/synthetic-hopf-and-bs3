{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixDescent where

-- The H invariant of π₁₄(S⁶) takes values in π₁₃(S¹⁰) = C₂₄.
-- Every even value can be realized by a class killed by suspension.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; ∙Π; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isInKer; isInIm; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import StemSeven.Cyclic120 as Cyclic
open import StableStems.TwoValues using (module Pair)
open import StableStems.Range using (module Stem)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fifth-stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (module StableRight; unit-left)
import JamesExact
import Toda

-- A map into C₂₄ costs only one binary label if its even part can
-- be corrected inside the kernel of the map we wish to bound.
module Parity {A B C D : Group₀} (i : GroupHom A B) (p : GroupHom B C)
  (comm : Comm C) (e : GroupEquiv (ℤGroup/ 24) C)
  (exact : (x : fst B) → isInKer p x → isInIm i x)
  (h : GroupHom B D) where
  private
    module B = GroupStr (snd B)
    module C = GroupStr (snd C)
    module D = GroupStr (snd D)
    open IsGroupHom
    module Chart = Cyclic.Chart 23 C e
    scale = Torsion.scale C comm 12
    χ = compGroupHom p scale
    y = fst scale Chart.generator
    module P = Pair C y (sym (multiply C Chart.generator 2 12) ∙ Chart.period _)

    labels : Fin 2 → fst C
    labels (0 , _) = C.1g
    labels _ = y

    cover : (z : fst C) → Σ[ l ∈ Fin 2 ] labels l ≡ fst scale z
    cover z with P.times (fst (invEq (fst e) z))
    ... | inl a = fzero , sym a ∙ sym (homPresℤ· scale Chart.generator (pos (fst (invEq (fst e) z))))
      ∙ cong (fst scale) (Chart.generates z)
    ... | inr b = fone , sym b ∙ sym (homPresℤ· scale Chart.generator (pos (fst (invEq (fst e) z))))
      ∙ cong (fst scale) (Chart.generates z)

  colour : fst B → Fin 2
  colour x = fst (cover (fst p x))

  Correct = (z : fst C) → PT.∥ Σ[ w ∈ fst B ]
    (fst p w ≡ pos 2 ℤ[ C ]· z) × isInKer h w ∥₁

  abstract
    descend : Correct → (x : fst B) → isInKer χ x → isInIm (compGroupHom i h) (fst h x)
    descend correct x zero = PT.rec PT.squash₁ (λ { (w , eq , kill) →
      PT.map (λ { (a , v) → a , cong (fst h) v ∙ pres· (snd h) x (B.inv w)
        ∙ cong (fst h x D.·_) (presinv (snd h) w ∙ cong D.inv kill ∙ inv-one)
        ∙ D.·IdR _ })
        (exact (x B.· B.inv w) (pres· (snd p) x (B.inv w)
          ∙ cong (fst p x C.·_) (presinv (snd p) w ∙ cong C.inv (eq ∙ snd half))
          ∙ C.·InvR _)) }) (correct (fst half))
      where
      half : Σ[ z ∈ fst C ] pos 2 ℤ[ C ]· z ≡ fst p x
      half = Chart.divide 11 2 refl (fst p x) zero
      inv-one : D.inv D.1g ≡ D.1g
      inv-one = sym (D.·IdL _) ∙ D.·InvR _

    same : Correct → (x y : fst B) → colour x ≡ colour y →
      isInIm (compGroupHom i h) (fst h (x B.· B.inv y))
    same correct x z q = descend correct (x B.· B.inv z)
      (pres· (snd χ) x _ ∙ cong (fst χ x C.·_) (presinv (snd χ) z
        ∙ cong C.inv (sym (snd (cover (fst p z))) ∙ cong labels (sym q)
          ∙ snd (cover (fst p x)))) ∙ C.·InvR _)

module J = JamesExact.On 3
module R = J.Degree 12
A₅ = π'Gr 12 (S₊∙ 5)
A₆ = π'Gr 13 (S₊∙ 6)
A₇ = π'Gr 14 (S₊∙ 7)
E₅ : GroupHom A₅ A₆
E₅ = suspMapπ'Hom 12
E₆ : GroupHom A₆ A₇
E₆ = suspMapπ'Hom 13

G = π'Gr 12 J.cf
H = Stem.G 3 5
p = π'∘∙Hom 12 J.project
i = π'∘∙Hom 12 J.bottom

private
  S = S₊∙ 9
  d = ∙Π (idfun∙ S) (idfun∙ S)
  module T = Toda.Triple (idfun∙ (S₊∙ 5)) J.attach d
  open IsGroupHom

  double : ∣ d ∣₂ ≡ pos 2 ℤ[ π'Gr 8 S ]· ∣ idfun∙ S ∣₂
  double = sym (cong (M._·_ ∣ idfun∙ S ∣₂) (M.·IdR ∣ idfun∙ S ∣₂))
    where module M = GroupStr (snd (π'Gr 8 S))

  -- For a degree-two coextension in J₂(S⁵), the realization has
  -- degree 11 into S⁶. Its suspension lands in the zero fifth stem.
  module Choice (u : T.Right) where
    v = T.coextension u
    t = compGroupHom R.realize E₆

    abstract
      value : (a : S₊∙ 12 →∙ S) → fst p ∣ v ∘∙ suspMap 11 a ∣₂ ≡ pos 2 ℤ[ H ]· ∣ suspMap 11 a ∣₂
      value a = cong ∣_∣₂ (sym (∘∙-assoc J.project v (suspMap 11 a)) ∙ cong (_∘∙ suspMap 11 a) (T.lift u)
          ∙ sym (suspend-composite-at 8 11 d a))
        ∙ cong (fst up) (cong (fst pre) double ∙ homPresℤ· pre ∣ idfun∙ S ∣₂ (pos 2)
          ∙ cong (pos 2 ℤ[ Stem.G 3 4 ]·_) (unit-left a))
        ∙ homPresℤ· up ∣ a ∣₂ (pos 2)
        where
        up : GroupHom (Stem.G 3 4) H
        up = suspMapπ'Hom 11
        pre : GroupHom (π'Gr 8 S) (Stem.G 3 4)
        pre = StableRight.precompose 3 4 a S

      killed : (a : S₊∙ 12 →∙ S) → isInKer t ∣ v ∘∙ suspMap 11 a ∣₂
      killed a = cong (fst E₆) (J.natural 12 9 v (suspMap 11 a))
        ∙ vanish (fst (J.Degree.realize 9) ∣ v ∣₂)
        where
        b : S₊∙ 14 →∙ S₊∙ 11
        b = suspMap 12 (suspMap 11 a)
        pre : GroupHom (π'Gr 11 (S₊∙ 7)) A₇
        pre = StableRight.precompose 3 7 (suspMap 13 b) (S₊∙ 7)
        vanish : (z : fst (π'Gr 10 (S₊∙ 6))) → fst E₆ (ST.map (_∘∙ b) z) ≡ 1π' 15
        vanish = ST.elim (λ _ → ST.isSetPathImplicit) λ y →
          cong ∣_∣₂ (suspend-composite-at 10 13 y b)
          ∙ cong (fst pre) (isContr→isProp (fifth-stem 0) ∣ suspMap 10 y ∣₂ (1π' 12))
          ∙ pres1 (snd pre)

    Correct : fst H → Type₀
    Correct z = PT.∥ Σ[ w ∈ fst G ] (fst p w ≡ pos 2 ℤ[ H ]· z) × isInKer t w ∥₁

    correct : (z : fst H) → Correct z
    correct z = subst Correct (secEq e z) (on-source (invEq e z))
      where
      e = fst (Stem.step 3 4)
      on-source : (a : fst (Stem.G 3 4)) → Correct (fst e a)
      on-source = ST.elim (λ _ → isProp→isSet PT.squash₁)
        λ a → PT.∣ ∣ v ∘∙ suspMap 11 a ∣₂ , value a , killed a ∣₁

module With (chart : GroupEquiv (ℤGroup/ 2) (π'Gr 8 (S₊∙ 5))) where
  private
    abstract
      choices : PT.∥ T.Right ∥₁
      choices = Iso.fun ST.PathIdTrunc₀Iso
        (cong (fst post) double ∙ homPresℤ· post ∣ idfun∙ S ∣₂ (pos 2)
          ∙ Cyclic.Chart.period 1 (π'Gr 8 (S₊∙ 5)) chart (fst post ∣ idfun∙ S ∣₂))
        where
        post : GroupHom (π'Gr 8 S) (π'Gr 8 (S₊∙ 5))
        post = π'∘∙Hom 8 J.attach

  module Along {K : Group₀} (f : GroupHom A₇ K) where
    upper = compGroupHom E₆ f
    lower = compGroupHom E₅ upper
    Stage = fst G
    h = compGroupHom R.realize upper
    private
      module P = Parity i p (π'-comm 11 {A = S₊∙ 10}) (third-stem 5)
        (R.exact (0 , refl)) h
      module B = GroupStr (snd G)
      module D = GroupStr (snd K)
      correct-by : T.Right → P.Correct
      correct-by u z = PT.map (λ { (w , t , a) → w , t , cong (fst f) a ∙ pres1 (snd f) })
        (Choice.correct u z)
    colour = P.colour

    abstract
      cover : (x : fst A₆) → PT.∥ Σ[ v ∈ Stage ] fst h v ≡ fst upper x ∥₁
      cover x = PT.map (λ { (v , q) → v , cong (fst upper) q }) (R.onto (1 , refl) x)

      same : (x y : Stage) → colour x ≡ colour y →
        isInIm lower (fst h x D.· D.inv (fst h y))
      same x y q = PT.rec PT.squash₁ (λ u →
        PT.map (λ { (a , t) → a , cong (fst upper) (sym (R.realize-bottom a)) ∙ t
          ∙ pres· (snd h) x _ ∙ cong (fst h x D.·_) (presinv (snd h) y) })
          (P.same (correct-by u) x y q)) choices

      correct : P.Correct
      correct z = PT.rec PT.squash₁ (λ u → correct-by u z) choices
