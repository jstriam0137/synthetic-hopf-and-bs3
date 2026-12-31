{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenNinthEntrance where

-- The corrected James comparison may have a kernel in degree 25.
-- Every correction is a third-stem composite. Such composites
-- have zero octonionic coordinate, so they cannot erase the
-- ternary part of the Whitehead column.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (Period)
open import EightLetterComparison using (James; Agreement)
open import EightLetterFibre using (X)
import EightLetterFibre
import EightLetterTop
import CyclicColumnKernel
import LoopHopf
open IsGroupHom

module L = LoopHopf.Between X (S₊∙ 16)
A = π'Gr 24 X
Y = π'Gr 26 (S₊∙ 9)
U = π'Gr 24 (S₊∙ 15)
V = π'Gr 26 (S₊∙ 17)
E₇ = suspMapπ'Hom {A = S₊∙ 7} 23
E₈ = suspMapπ'Hom {A = X} 24
E = suspMapπ'Hom {A = X} 25

Bottom = (v : S₊∙ 22 →∙ X) (x : π' 25 (S₊∙ 22)) → isInIm E₇ (fst (π'∘∙Hom 24 v) x)

module At (one : Killed 2 (π'Gr 22 (S₊∙ 22))) (two : Killed 2 (π'Gr 23 (S₊∙ 22)))
  (e : GroupEquiv (ℤGroup/ 6) U) (f : GroupEquiv (ℤGroup/ 6) V)
  (P : GroupHom U A) (zero : (x : fst U) → isInKer E₈ (fst P x))
  (detect : (x : fst U) → isInIm E₇ (fst P x) → Period 2 U x) (bottom : Bottom)
  (h : James) (a : Agreement h) where
  module Top = EightLetterTop.At one two h a
  open EightLetterFibre.On h a using (module F; module G; j)
  module H = L.With h j (λ _ → refl) 24 using (lower)
  module Next = L.With h j (λ _ → refl) 25
  module Source = L.Source 25
  module Target = L.Target 25 using (adj; down; up)
  i = G.A→B 24
  d = compGroupHom Target.down (F.B→fib 24)
  private
    module C = CyclicColumnKernel.At (π'-comm 23 {A = F.fib}) 5 e f (compGroupHom P i) d
      using (module X; bounded; point)
  Test = T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁

  D = π'Gr 25 F.fib
  B = π'Gr 24 G.fib
  project = compGroupHom Next.project Source.up
  j₈ = G.A→B 25
  boundary = G.B→fib 24
  inject = G.fib→A 24

  private
    abstract
      point : isInIm d C.point
      point = T.map (λ { (v , t) → fst Target.up v ,
        cong (fst (F.B→fib 24)) (Iso.ret (fst Target.adj) v) ∙ t })
        (F.Ker-fib→A⊂Im-B→fib 24 C.point (H.lower (fst P C.X.generator)
          ∙ cong (fst (L.Source.down 24)) (zero C.X.generator)
          ∙ pres1 (snd (L.Source.down 24))))

      composite : (v : S₊∙ 22 →∙ G.fib) (z : π' 25 (S₊∙ 22)) →
        isInIm E₇ (fst (G.fib→A 24) (fst (π'∘∙Hom 24 v) z))
      composite v z = subst (isInIm E₇) (compare z) (bottom ((fst , refl) ∘∙ v) z)
        where
        compare : (z : π' 25 (S₊∙ 22)) →
          fst (π'∘∙Hom 24 ((fst , refl) ∘∙ v)) z ≡ fst (G.fib→A 24) (fst (π'∘∙Hom 24 v) z)
        compare = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc (fst , refl) v g)

      correction : Test → (x : fst A) → isInKer i x → isInIm E₇ x
      correction t x p = T.rec T.squash₁ (λ { (v , onto) → T.rec T.squash₁ (λ { (y , q) →
        T.rec T.squash₁ (λ { (z , r) → subst (isInIm E₇) (cong (fst (G.fib→A 24)) r ∙ q)
          (composite v z) }) (onto y) }) (G.Ker-A→B⊂Im-fib→A 24 x p) }) (Top.covers t)

      visible : Test → (x : fst V) → isInKer d x → Period 2 V x
      visible t = C.bounded 2 (λ x p → detect x (correction t _ p)) point

  abstract
    binary : Test → (x : fst Y) → Period 2 V (fst (L.H h 25) x)
    binary t x = visible t _ (F.Im-A→B⊂Ker-B→fib 24 _
      T.∣ fst Source.down x , sym (Iso.ret (fst Target.adj) _) ∣₁)

    doubles : Test → (y : fst Y) → isInIm project (pos 2 ℤ[ Y ]· y)
    doubles t y = let x = pos 2 ℤ[ Y ]· y in T.map (λ { (v , q) →
      v , cong (fst Source.up) q ∙ Iso.sec Next.adj x })
      (F.Ker-A→B⊂Im-fib→A 25 (fst Source.down x)
        (sym (Iso.ret (fst Target.adj) _) ∙ cong (fst Target.down)
          (homPresℤ· (L.H h 25) y (pos 2) ∙ binary t y) ∙ pres1 (snd Target.down)))

    into-seven : Test → (z : fst B) → isInIm E₇ (fst inject z)
    into-seven t z = correction t _ (G.Im-fib→A⊂Ker-A→B 24 _ T.∣ z , refl ∣₁)
