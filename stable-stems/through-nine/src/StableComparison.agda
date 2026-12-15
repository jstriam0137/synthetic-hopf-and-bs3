{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'Iso)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Residues using (reduce)
open import UnstableInvolution using (unique)
open import SuspendedClasses using (S; up∙; compose; module Right; conn; cone; module Five; compose-class)
import ConeDifference
import ConeSuspension
open import JoinComparison using (sign)

-- The two sign changes in the join have opposite parity. The ambiguity
-- from choosing a factorization over the top cell is killed by ν.
open IsGroupHom

natural : {G H : Group₀} (f : GroupHom G H) (s : Bool) (x : fst G) →
  fst f (sign G s x) ≡ sign H s (fst f x)
natural f false x = refl
natural f true x = presinv (snd f) x

module Signs (T : Group₀) where
  open GroupStr (snd T)
  open GroupTheory T

  fixed : (z : fst T) → pos 2 ℤ[ T ]· z ≡ 1g → (s : Bool) → sign T s z ≡ z
  fixed z two false = refl
  fixed z two true = sym (invUniqueL {g = z} {h = z} (cong (z ·_) (sym (·IdR z)) ∙ two))

  solve : (s : Bool) (x y : fst T) → pos 4 ℤ[ T ]· x ≡ 1g →
    sign T (not s) x ≡ y · sign T s x → y ≡ pos 2 ℤ[ T ]· x
  solve true x y four p = ·CancelR (inv x) (sym p ∙ sym (·IdR x)
    ∙ cong (x ·_) (sym (·InvR x)) ∙ ·Assoc x x (inv x)
    ∙ cong (λ z → (x · z) · inv x) (sym (·IdR x)))
  solve false x y four p = ·CancelR x (sym p ∙ sym (invUniqueL {g = (pos 2 ℤ[ T ]· x) · x} {h = x}
    (sym (·Assoc _ x x) ∙ cong ((pos 2 ℤ[ T ]· x) ·_) (cong (x ·_) (sym (·IdR x)))
      ∙ cong ((pos 2 ℤ[ T ]· x) ·_) (sym (·IdR _)) ∙ sym (multiply T x 2 2) ∙ four)))

module Compare {G H T : Group₀} (p : GroupHom G H) (mono : isMono p)
  (r : GroupHom G T) (v : fst G)
  (e : GroupEquiv (ℤGroup/ 24) H) (mark : fst (fst e) (1 , tt) ≡ fst p v)
  (four : pos 4 ℤ[ T ]· fst r v ≡ GroupStr.1g (snd T)) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    module C = GroupStr (snd T)
    h = fst (fst e) (12 , tt)

    nonzero : ¬ (h ≡ B.1g)
    nonzero q = snotz (cong fst (sym (retEq (fst e) (12 , tt))
      ∙ cong (invEq (fst e)) (q ∙ sym (pres1 (snd e))) ∙ retEq (fst e) (0 , tt)))

    twice : pos 2 ℤ[ H ]· h ≡ B.1g
    twice = sym (homPresℤ· (GroupEquiv→GroupHom e) (12 , tt) (pos 2))
      ∙ cong (fst (fst e)) (toℕ-injective {k = 24} (reduce 23 (12 , tt) 2))
      ∙ pres1 (snd e)

    half : fst p (pos 12 ℤ[ G ]· v) ≡ h
    half = homPresℤ· p v (pos 12) ∙ cong (pos 12 ℤ[ H ]·_) (sym mark)
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos 12))

    vanish : fst r (pos 12 ℤ[ G ]· v) ≡ C.1g
    vanish = homPresℤ· r v (pos 12) ∙ multiply T (fst r v) 3 4
      ∙ cong (pos 3 ℤ[ T ]·_) four ∙ rUnitℤ· T (pos 3)

    ambiguity : (w u : fst G) (d : fst H) → fst p w ≡ fst p u B.· d →
      pos 2 ℤ[ H ]· d ≡ B.1g → fst r w ≡ fst r u
    ambiguity w u d eq two with unique e h d nonzero twice two
    ... | inl z = cong (fst r) (mono {w} {u} (eq ∙ cong (fst p u B.·_) z ∙ B.·IdR _))
    ... | inr z = cong (fst r) (mono {w} {u A.· (pos 12 ℤ[ G ]· v)} (eq
      ∙ cong (fst p u B.·_) (z ∙ sym half) ∙ sym (pres· (snd p) u _)))
      ∙ pres· (snd r) u _ ∙ cong (fst r u C.·_) vanish ∙ C.·IdR _

  abstract
    conclude : (s : Bool) (w : fst G) (d : fst H) (y : fst T) →
      fst p w ≡ sign H s (fst p v) B.· d →
      pos 2 ℤ[ H ]· d ≡ B.1g →
      sign T (not s) (fst r v) ≡ y C.· fst r w →
      y ≡ pos 2 ℤ[ T ]· fst r v
    conclude s w d y eq two prod = Signs.solve T s (fst r v) y four (prod
      ∙ cong (y C.·_) (ambiguity w (sign G s v) d
        (eq ∙ cong (B._· d) (sym (natural p s v))) two ∙ natural r s v))

-- Compare iFv with 2vν in the ninth suspension of the two-cell complex.
module Suspended (η : S₊∙ 7 →∙ S₊∙ 6) (ν : S₊∙ 11 →∙ S₊∙ 8)
  (v : S₊∙ 11 →∙ PointedArrow.Cofiber η) (F : S 12 (PointedArrow.Cofiber η) →∙ S₊∙ 15) where

  module J = JoinComparison.On η ν v F
  open J using (B; q; i; Z; u; X; Y)
  private
    G = π'Gr 19 Z
    H = π'Gr 19 (S₊∙ 17)
    T = π'Gr 22 Z
    module R = GroupStr (snd H)
    module P = GroupStr (snd T)
    V = ∣ up∙ 9 v ∣₂
    p = π'∘∙Hom 19 u
    r = Right.pre (up∙ 11 ν) Z

  module With (lifted : q ∘∙ v ≡ ν)
    (e : GroupEquiv (ℤGroup/ 24) H) (mark : fst (fst e) (1 , tt) ≡ ∣ up∙ 9 ν ∣₂)
    (two-η : pos 2 ℤ[ π'Gr 19 (S₊∙ 19) ]· ∣ up∙ 13 η ∣₂ ≡ 1π' 20)
    (four : pos 4 ℤ[ T ]· X ≡ 1π' 23) where
    private
      project : (k : ℕ) → up∙ k q ∘∙ up∙ k v ≡ up∙ k ν
      project k = sym (compose k q v) ∙ cong (up∙ k) lifted

      module Calc = Compare {G = G} {H = H} {T = T} p (ConeSuspension.mono η)
        r V e (mark ∙ sym (cong ∣_∣₂ (project 9))) four

      two : (κ : S₊∙ 19 →∙ S₊∙ 17) → pos 2 ℤ[ H ]· ∣ κ ∘∙ up∙ 13 η ∣₂ ≡ R.1g
      two κ = sym (homPresℤ· h ∣ up∙ 13 η ∣₂ (pos 2)) ∙ cong (fst h) two-η
        ∙ IsGroupHom.pres1 (snd h)
        where h = π'∘∙Hom 19 κ

      remove : (b : Bool) → sign T b Y ≡ pos 2 ℤ[ T ]· X → Y ≡ pos 2 ℤ[ T ]· X
      remove false res = res
      remove true res = sym (GroupTheory.invInv T Y) ∙ cong P.inv res
        ∙ Signs.fixed T (pos 2 ℤ[ T ]· X) (sym (multiply T X 2 2) ∙ four) true

      abstract
        evaluate : J.Data → Y ≡ pos 2 ℤ[ T ]· X
        evaluate (A , L , f , b , s , agree , kill , top , f-sign , A-sign , L-sign) =
          PT.rec (ST.squash₂ _ _) (λ { (w , κ , on-v , on-top) →
            remove b (Calc.conclude s ∣ w ∣₂ ∣ κ ∘∙ up∙ 13 η ∣₂ (sign T b Y)
              (on-top ∙ cong (R._· ∣ κ ∘∙ up∙ 13 η ∣₂)
                (f-sign ∙ cong (sign H s) (sym (cong ∣_∣₂ (project 9)))))
              (two κ)
              (sym A-sign ∙ on-v ∙ cong₂ P._·_ L-sign
                (cong ∣_∣₂ (cong (w ∘∙_) (project 12))))) })
            (ConeDifference.On.factor η {T = S 8 B} v A L u f agree kill top)

    abstract
      formula : ∣ F ∘∙ up∙ 12 i ∣₂ ≡ ∣ up∙ 7 ν ∣₂ → Y ≡ pos 2 ℤ[ T ]· X
      formula bottom = PT.rec (ST.squash₂ _ _) evaluate (J.compare bottom)

-- Descend the equation along Freudenthal. Keeping the equivalence of
-- cofibers explicit allows both sides to be read on the marked maps.
module On (η : S₊∙ 7 →∙ S₊∙ 6) (ν : S₊∙ 11 →∙ S₊∙ 8)
  (v : S₊∙ 11 →∙ PointedArrow.Cofiber η)
  (f : S 7 (PointedArrow.Cofiber η) →∙ S₊∙ 10)
  {D : Pointed₀} (d : S 4 (PointedArrow.Cofiber η) ≃∙ D) where
  private
    module C = Suspended η ν v (up∙ 5 f)
    open C.J using (B; q; i; Z; X; Y)
    e = ≃∙map d
    i₄ = up∙ 4 i
    v₄ = up∙ 4 v
    v₇ = up∙ 7 v
    ν₇ = up∙ 7 ν

    G = π'Gr 22 Z
    H = π'Gr 17 D
    x = ∣ (e ∘∙ v₄) ∘∙ ν₇ ∣₂
    y = ∣ (e ∘∙ i₄) ∘∙ (f ∘∙ v₇) ∣₂

    module Step = Five (S 4 B) (conn {B} 7 4 (cone η))
    suspend₅ = Step.stable 17 ≤-refl
    change = π'Iso 17 d
    down : GroupEquiv G H
    down = compGroupEquiv {F = G} {G = π'Gr 17 (S 4 B)} {H = H} (invGroupEquiv suspend₅) change
    send = GroupEquiv→GroupHom down

    abstract
      on-map : (g : S₊∙ 18 →∙ S 4 B) → fst send ∣ up∙ 5 g ∣₂ ≡ ∣ e ∘∙ g ∣₂
      on-map g = cong (fst (fst change)) (cong (invEq (fst suspend₅))
        (sym (Step.on-map 17 ≤-refl g)) ∙ retEq (fst suspend₅) ∣ g ∣₂)

      on-X : fst send X ≡ x
      on-X = cong (fst send) (sym (compose-class 5 v₄ ν₇)) ∙ on-map (v₄ ∘∙ ν₇)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc e v₄ ν₇))

      on-Y : fst send Y ≡ y
      on-Y = cong (fst send) (cong ∣_∣₂ (∘∙-assoc (up∙ 5 i₄) (up∙ 5 f) (up∙ 5 v₇)
          ∙ cong (up∙ 5 i₄ ∘∙_) (sym (compose 5 f v₇)))
          ∙ sym (compose-class 5 i₄ (f ∘∙ v₇)))
        ∙ on-map (i₄ ∘∙ (f ∘∙ v₇)) ∙ cong ∣_∣₂ (sym (∘∙-assoc e i₄ (f ∘∙ v₇)))

      four-X : pos 4 ℤ[ H ]· x ≡ 1π' 18 → pos 4 ℤ[ G ]· X ≡ 1π' 23
      four-X four = sym (retEq (fst down) (pos 4 ℤ[ G ]· X))
        ∙ cong (invEq (fst down)) (homPresℤ· send X (pos 4)
          ∙ cong (pos 4 ℤ[ H ]·_) on-X ∙ four ∙ sym (IsGroupHom.pres1 (snd send)))
        ∙ retEq (fst down) (1π' 23)

  abstract
    formula : q ∘∙ v ≡ ν → ∣ f ∘∙ up∙ 7 i ∣₂ ≡ ∣ up∙ 2 ν ∣₂ →
      (chart : GroupEquiv (ℤGroup/ 24) (π'Gr 19 (S₊∙ 17))) →
      fst (fst chart) (1 , tt) ≡ ∣ up∙ 9 ν ∣₂ →
      pos 2 ℤ[ π'Gr 19 (S₊∙ 19) ]· ∣ up∙ 13 η ∣₂ ≡ 1π' 20 →
      pos 4 ℤ[ H ]· x ≡ 1π' 18 → y ≡ pos 2 ℤ[ H ]· x
    formula p bottom chart mark two four = sym on-Y
      ∙ cong (fst send) (C.With.formula p chart mark two (four-X four)
         (sym (compose-class 5 f (up∙ 7 i)) ∙ cong (ST.map (up∙ 5)) bottom))
      ∙ homPresℤ· send X (pos 2) ∙ cong (pos 2 ℤ[ H ]·_) on-X
